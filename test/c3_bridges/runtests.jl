using Test
using Distributions
using HiGHS
import MarkovCategories as MC
import CategoricalBayesianNetworks as CBN
import CategoricalDecisionAnalysis as CDA
import ResilienceCore as RC
import EcologicalMonitoring as EM
import ExpertElicitation as EE
import BayesianNetworkLearning as BNL

@testset "Track C.3: Observation, Elicitation & Learning Functor Bridges" begin
    @testset "1. MarkovCategories bridges" begin
        # 1a. EcologicalMonitoring: exact rational disintegration & Markov laws
        ch_avail = EM.edna_availability_channel(3 // 4, 2)
        ch_pcr = EM.edna_pcr_channel(2 // 3, 2, 2)
        ch_id = EM.identity_channel([:unoccupied, :occupied]; name = :occupancy)
        @test MC.is_deterministic(ch_id)
        @test !MC.is_deterministic(ch_avail)

        prior = [1 // 3, 2 // 3]
        dis = MC.disintegrate(prior, ch_avail)
        @test dis.verified
        @test eltype(dis.conditional.table) <: Rational
        em_post = EM.posterior_belief(prior, ch_avail)
        @test vec(dis.marginal.table) == em_post.evidence

        laws = MC.copy_discard_laws(ch_id, ch_avail, ch_pcr; check_markov = true)
        @test laws.all_passed

        # 1b. ExpertElicitation: ElicitedCPT -> MarkovCategories
        ecpt = EE.noisy_or_cpt(
            [0.3]; leak = 0.0, parent_names = [:threat],
            child_name = :decline, parent_states = [[:absent, :present]],
            child_states = [:absent, :present]
        )
        @test !MC.is_deterministic(ecpt)
        ecpt_det = EE.noisy_or_cpt(
            [0.0]; leak = 0.0, parent_names = [:threat],
            child_name = :decline, parent_states = [[:absent, :present]],
            child_states = [:absent, :present]
        )
        @test MC.is_deterministic(ecpt_det)
        dis_e = MC.disintegrate([0.4, 0.6], ecpt)
        @test dis_e.verified

        # 1c. BayesianNetworkLearning: BNGraph d-separation, exact DiscreteCPT & DiscreteBNFit disintegration
        dag = BNL.BNGraph([:rain, :wet, :slip], [(:rain, :wet), (:wet, :slip)])
        @test MC.d_separated(dag, :rain, :slip, [:wet]) ==
            BNL.d_separated(dag, :rain, :slip, [:wet])
        @test MC.d_separated(dag, :rain, :slip, Symbol[]) == false

        # Synthetic exact dataset matching rain -> wet -> slip
        codes = [1 1 1; 1 1 1; 1 2 2; 2 1 1; 2 2 2; 2 2 2; 2 2 1; 1 1 2]
        ds = BNL.DiscreteDataset(
            [:rain, :wet, :slip],
            [[:dry, :rain], [:dry, :wet], [:no, :yes]], codes
        )
        fit = BNL.fit_bn_mle(dag, ds)
        @test !MC.is_deterministic(fit.cpts[:wet]; exact = true)
        dis_bn = MC.disintegrate(fit, :wet; exact = true)
        @test dis_bn.verified
        @test eltype(dis_bn.conditional.table) <: Rational
        @test MC.is_conditionally_independent(fit, :rain, :slip, :wet; exact = true)
    end

    @testset "2. CategoricalBayesianNetworks bridges" begin
        # 2a. BayesianNetworkLearning -> OpenBayesNet, wiring diagram, categorical_joint
        dag = BNL.BNGraph(
            [:habitat, :prey, :predator],
            [(:habitat, :prey), (:prey, :predator)]
        )
        codes = [1 1 1; 1 1 2; 1 2 2; 2 1 1; 2 2 1; 2 2 2; 2 2 2; 1 1 1]
        ds = BNL.DiscreteDataset(
            [:habitat, :prey, :predator],
            [[:poor, :good], [:low, :high], [:absent, :present]],
            codes
        )
        fit = BNL.fit_bn_bayes(dag, ds; iss = 2.0)

        obn = CBN.Open(fit; inputs = [:habitat], outputs = [:predator])
        @test obn isa CBN.OpenBayesNet
        @test CBN.inputs(obn) == [:habitat]
        @test CBN.outputs(obn) == [:predator]

        wd = CBN.to_wiring_diagram(fit)
        @test wd isa CBN.BayesWiringDiagram
        expr = CBN.to_free_expression(fit)
        gens = CBN.free_generators(fit)
        @test !isempty(gens)
        cj = CBN.categorical_joint(fit)
        @test sum(cj.table) ≈ 1.0 atol = 1.0e-10

        # 2b. ExpertElicitation -> OpenBayesNet & categorical_joint
        ec1 = EE.noisy_or_cpt(
            [0.2]; leak = 0.05, parent_names = [:fire],
            child_name = :canopy_loss,
            parent_states = [[:none, :severe]],
            child_states = [:intact, :lost]
        )
        ec2 = EE.noisy_or_cpt(
            [0.25]; leak = 0.1, parent_names = [:canopy_loss],
            child_name = :erosion,
            parent_states = [[:intact, :lost]],
            child_states = [:low, :high]
        )
        obn_e = CBN.Open([ec1, ec2])
        @test obn_e isa CBN.OpenBayesNet
        @test CBN.inputs(obn_e) == [:fire]
        @test Set(CBN.outputs(obn_e)) == Set([:canopy_loss, :erosion])
        cj_e = CBN.categorical_joint([ec1, ec2], Dict(:fire => [0.7, 0.3]))
        @test sum(cj_e.table) ≈ 1.0 atol = 1.0e-10
    end

    @testset "3. CategoricalDecisionAnalysis bridges" begin
        # 3a. EcologicalMonitoring: exact pipeline, Bayesian inverse, Blackwell garbling & Lean deficiency witness
        ch_fine = EM.occupancy_channel(3 // 4, 2)
        ch_coarse = EM.occupancy_channel(1 // 2, 1)
        fk_fine = CDA.finite_kernel(ch_fine)
        @test eltype(fk_fine.table) <: Rational

        prior = CDA.FiniteBelief([:unoccupied, :occupied], [1 // 2, 1 // 2])
        payoff = CDA.PayoffTable(
            [:survey_only, :manage], [:unoccupied, :occupied],
            Rational{Int}[10 0; 2 8]
        )
        cb = RC.coarsening_bound(ch_fine, ch_fine)
        pipe = CDA.observation_pipeline(prior, ch_fine, payoff; coarsening_bound = cb)
        @test pipe isa CDA.DecisionPipeline
        @test CDA.fidelity_bound(pipe) == 0.0
        @test CDA.value_of_information(pipe).evsi > 0

        inv_ch = CDA.bayesian_inverse(prior, ch_fine)
        @test inv_ch.evidence == EM.posterior_belief([1 // 2, 1 // 2], ch_fine).evidence

        # Blackwell deficiency lower-bound witness from two monitoring channels
        # Build two channels over the same states where ch_fine strictly beats ch_coarse
        ch_perf = EM.identity_channel([:unoccupied, :occupied])
        garb = CDA.is_garbling(ch_coarse, ch_perf)
        @test garb
        @test CDA.information_distance(ch_coarse, ch_perf) > 0

        witness_path = tempname() * ".json"
        CDA.export_deficiency_lower_bound_witness(
            witness_path, ch_coarse, ch_perf;
            epsilon = 0 // 1, optimizer = HiGHS.Optimizer
        )
        @test isfile(witness_path)

        # Live Lean 4 check_certificate verification on the exported monitoring witness!
        lean_dir = joinpath(@__DIR__, "..", "..", "proofs")
        if isfile(joinpath(lean_dir, ".lake", "build", "bin", "check_certificate"))
            cmd = Cmd(
                [
                    joinpath(lean_dir, ".lake", "build", "bin", "check_certificate"),
                    witness_path,
                ]
            )
            @test success(cmd)
        end
        rm(witness_path; force = true)

        # 3b. ExpertElicitation: credal belief_value, disagreement coarsening_bound & pipeline
        d1 = Beta(2, 5)
        d2 = Beta(5, 2)
        pool = EE.LinearPool([d1, d2], [0.5, 0.5]; expert_names = [:expert_a, :expert_b])
        grid = [0.0, 0.5, 1.0]
        bv = CDA.belief_value(pool, grid; state_labels = [:low, :high])
        @test bv isa CDA.CredalHull
        @test length(bv.generators) == 2

        payoff_e = CDA.PayoffTable(
            [:wait, :intervene], [:low, :high],
            [1.0 0.0; 0.4 0.8]
        )
        ch_e = CDA.finite_kernel(
            EM.occupancy_channel(
                0.8, 1;
                states = [:low, :high]
            )
        )
        pipe_e = CDA.observation_pipeline(pool, grid, ch_e, payoff_e)
        @test pipe_e isa CDA.DecisionPipeline
        @test CDA.total_error(pipe_e) > 0.0
        @test CDA.fidelity_bound(pipe_e) > 0.0

        # 3c. BayesianNetworkLearning: exact GradedCredalKernel & CredalBNFit pipeline
        dag = BNL.BNGraph([:state, :obs], [(:state, :obs)])
        codes = [1 1; 1 1; 1 2; 2 1; 2 2; 2 2]
        ds = BNL.DiscreteDataset([:state, :obs], [[:low, :high], [:neg, :pos]], codes)
        fit = BNL.fit_bn_mle(dag, ds)
        fk_bn = CDA.finite_kernel(fit.cpts[:obs]; exact = true)
        @test eltype(fk_bn.table) <: Rational

        cbn = BNL.fit_credal_bn(dag, ds; s = 1.0)
        gck = CDA.GradedCredalKernel(
            cbn.cpts[:obs]; grade = :strongly_independent,
            exact = true
        )
        @test gck isa CDA.GradedCredalKernel{Rational{Int}}
        @test length(gck.generators) >= 2

        pipe_bn = CDA.observation_pipeline(cbn, :state, ch_e, payoff_e)
        @test pipe_bn isa CDA.DecisionPipeline
    end
end
