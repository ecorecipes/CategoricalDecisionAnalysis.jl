# Phase D Wave 2 tests:
# - Bridge 3: ResilienceCore.CoarseningBound -> with_error -> fidelity_bound & Lean certificate
# - Bridge 4: observation_pipeline (FiniteKernel -> DecisionPipeline -> EVSI / deficiency witness)
# - Bridge 5: rollout_decision_pipeline -> pareto_compose, fidelity_bound, VOI
# - D.2.1: Genuine unrolled T-stage DecisionPipeline ACSet in adaptive_pipeline
# - D.2.2: Catlab pushout/coproduct compose & otimes with automatic α-renaming
# - D.2.3: First-class PipelineMorphism (naturality, composition, preserves_fidelity)
# - D.2.4: Wasserstein-1 fidelity bounds (1D exact CDF + general metric LP < TV)
# - D.2.5: Graded credal kernels (associative tensor_graded, lower/upper expectations)
# - D.2.6: DAG-general fidelity bound (exact on chains, strictly tighter on parallel branches)

using JSON: JSON
using ResilienceCore: ResilienceCore

const _HAS_CHYTRIDIOMYCOSIS = Base.find_package("Chytridiomycosis") !== nothing
if _HAS_CHYTRIDIOMYCOSIS
    @eval using Chytridiomycosis: Chytridiomycosis
end

@testset "Phase D Wave 2 extensions and bridges" begin
    rng = Xoshiro(20261129)

    @testset "Bridge 3: ResilienceCore.CoarseningBound in with_error" begin
        st = :state => [:low, :high]
        act = :action => [:wait, :treat]
        out = :outcome => [:bad, :good]
        K_exact = Rational{Int}[4//5 1//5; 1//5 4//5]
        K_approx = Rational{Int}[3//4 1//4; 1//4 3//4]
        # Exact TV distance between columns is 1//20 = 0.05 (dyadic upper bound 1//16 = 0.0625)
        @test kernel_distance(K_exact, K_approx) == 1 // 20

        # Build a pipeline where :model is a consequence box from (action, state) -> outcome
        T_approx = cat(K_approx, K_approx; dims=3)
        T_approx = permutedims(T_approx, (1, 3, 2))  # (outcome, action, state)
        p = decision_pipeline(belief_box(:prior, st, [1 // 2, 1 // 2]),
                              policy_box(:manager, (), act),
                              consequence_box(:model, (act, st), out, T_approx),
                              utility_box(:frogs, out, [10, 90]))

        # :tv CoarseningBound
        b_tv = ResilienceCore.coarsening_bound(:full_model, :surrogate_model, 1 / 16;
                                               metric=:tv, method=:surrogate,
                                               note="trajectory surrogate")
        p_tv = with_error(p, :model, b_tv)
        @test box_errors(p_tv)[:model] == 1 / 16
        @test total_error(p_tv) == 1 / 16
        @test fidelity_bound(p_tv) == 2 * 80 * (1 / 16)
        ev = last(history(p_tv))
        @test ev.kind === :with_error && ev.target === :model
        @test ev.error_bound == 1 / 16
        @test occursin("full_model", ev.note) && occursin("surrogate_model", ev.note)
        @test occursin("trajectory surrogate", ev.note)

        # Pair syntax :model => bound matches positional form
        @test with_error(p, :model => b_tv) == p_tv

        # :l1 CoarseningBound converts via 0.5 * error_bound to TV
        b_l1 = ResilienceCore.coarsening_bound(:full_model, :surrogate_model, 1 / 8;
                                               metric=:l1, method=:lumping)
        p_l1 = with_error(p, :model, b_l1)
        @test box_errors(p_l1)[:model] == 1 / 16
        @test fidelity_bound(p_l1) == fidelity_bound(p_tv)

        # Composed CoarseningBound -> with_error -> Lean fidelity-chain-certificate/1
        b1 = ResilienceCore.coarsening_bound(:fine, :mid, 1 / 32; metric=:tv)
        b2 = ResilienceCore.coarsening_bound(:mid, :coarse, 1 / 32; metric=:tv)
        b_chain = ResilienceCore.compose_bounds(b1, b2)
        p_chain = with_error(p, :model, b_chain)
        @test box_errors(p_chain)[:model] == 1 / 16
        cert_buf = IOBuffer()
        export_fidelity_chain_certificate(cert_buf, [K_exact], [K_approx];
                                          range=utility_range(p_chain),
                                          errors=[Rational{BigInt}(box_errors(p_chain)[:model])])
        cert = JSON.parse(String(take!(cert_buf)))
        @test cert["schema"] == FIDELITY_CHAIN_CERTIFICATE_SCHEMA
        @test cert["range"] == "80"
        @test cert["bound"] == "10"

        # Non-TV/L1 metrics refused by with_error
        b_sp = ResilienceCore.coarsening_bound(:a, :b, 0.1; metric=:spectral)
        b_w = ResilienceCore.coarsening_bound(:a, :b, 0.1; metric=:wasserstein)
        @test_throws ArgumentError with_error(p, :model, b_sp)
        @test_throws ArgumentError with_error(p, :model, b_w)

        # ResilienceCore derivation ledger preserves CoarseningBound event
        ledger = ResilienceCore.derivation_ledger(p_tv; model_name=:surrogate_pipe)
        @test any(e -> e.kind === :with_error && e.error_bound == 1 / 16, ledger.events)
    end

    @testset "Bridge 4: observation_pipeline -> VOI, structural test & deficiency witness" begin
        states = [:unoccupied, :occupied]
        prior = FiniteBelief(states, [1 // 2, 1 // 2])
        payoff = PayoffTable([:monitor, :treat], states, Rational{Int}[100 10; 70 75])

        # Exact binomial occupancy channels: 1 visit vs 3 visits (p_detect = 3//5)
        p_det = 3 // 5
        L1 = Rational{Int}[1 1-p_det; 0 p_det]
        L3 = Rational{Int}[1 (1 - p_det)^3;
                           0 3*p_det*(1 - p_det)^2;
                           0 3*p_det^2*(1-p_det);
                           0 p_det^3]
        ch1 = finite_kernel(L1, :occupancy => states, :detections => [:d0, :d1])
        ch3 = finite_kernel(L3, :occupancy => states, :detections => [:d0, :d1, :d2, :d3])

        p1 = observation_pipeline(prior, ch1, payoff; name=:occ_1_visit)
        p3 = observation_pipeline(prior, ch3, payoff; name=:occ_3_visits)
        @test p1 isa DecisionPipeline && p3 isa DecisionPipeline
        @test evsi(p3) > evsi(p1) > 0
        @test value_of_information(p3).evpi == value_of_information(p1).evpi
        @test history(p3)[1].target === :occ_3_visits

        # Structural VOI test: blind policy can benefit from observing :detections, and
        # noisy policy can still benefit from observing latent :occupancy
        p1_blind = observation_pipeline(prior, ch1, payoff; observe=false)
        @test observation_can_matter(p1_blind, :detections)
        @test observation_can_matter(p3, :occupancy)

        # Exact Lean policy certificate and deficiency lower-bound witness (n=1 cannot simulate n=3)
        pol_buf = IOBuffer()
        export_policy_certificate(pol_buf, p3)
        pol_doc = JSON.parse(String(take!(pol_buf)))
        @test pol_doc["schema"] == POLICY_CERTIFICATE_SCHEMA

        def_buf = IOBuffer()
        export_deficiency_lower_bound_witness(def_buf, observation_experiment(p1),
                                              observation_experiment(p3))
        def_doc = JSON.parse(String(take!(def_buf)))
        @test def_doc["schema"] == DEFICIENCY_WITNESS_SCHEMA

        # Mismatched state labels refused
        bad_ch = finite_kernel(L1, :occupancy => [:a, :b], :detections => [:d0, :d1])
        @test_throws WireMismatchError observation_pipeline(prior, bad_ch, payoff)
    end

    @testset "Bridge 5: rollout_decision_pipeline -> pareto_compose, fidelity, VOI" begin
        states = [:low, :high]
        actions = [:wait, :treat]
        prior = FiniteBelief(states, [3 // 5, 2 // 5])
        T_wait = finite_kernel(Rational{Int}[4//5 1//5; 1//5 4//5], :s => states,
                               :s_next => states)
        T_treat = finite_kernel(Rational{Int}[9//10 1//2; 1//10 1//2], :s => states,
                                :s_next => states)
        trans = [:wait => T_wait, :treat => T_treat]

        pay_frogs = PayoffTable(actions, states, Rational{Int}[10 4; 8 7])
        pay_effort = PayoffTable(actions, states, Rational{Int}[0 0; -3 -4])

        # Closed 2-stage rollout pipeline with surrogate bound on transition
        rp = rollout_decision_pipeline(prior, trans, pay_frogs; horizon=2,
                                       discount=9 // 10)
        @test rp isa DecisionPipeline
        @test length(pipeline_boxes(rp)) == 6   # prior, act_1, util_1, trans_1, act_2, util_2
        b_dyn = ResilienceCore.coarsening_bound(:full_dyn, :lumped_dyn, 1 // 20; metric=:tv)
        rp_err = with_error(rp, :trans_1, b_dyn)
        @test fidelity_bound(rp_err) > 0
        # trans_1 does not feed util_1, so dag_fidelity_bound strictly tightens fidelity_bound
        @test dag_fidelity_bound(rp_err) < fidelity_bound(rp_err)

        # Open multi-objective rollout stages compose identically under pareto_compose
        objs_pay = [:frogs => pay_frogs, :effort => pay_effort]
        stage1 = rollout_decision_pipeline(prior, trans, objs_pay; horizon=1,
                                           outputs=[:state_2])
        stage2 = rollout_decision_pipeline(nothing, trans, objs_pay; horizon=1,
                                           start_stage=2)
        obj_map = [:frogs => (:frogs_1, :frogs_2), :effort => (:effort_1, :effort_2)]
        pc = pareto_compose(stage1, stage2; objectives=obj_map)
        pf = open_pareto_front(compose(stage1, stage2); objectives=obj_map)
        @test pc.fronts == pf.fronts

        # Single-stage rollout with observation channel supports VOI directly
        obs_k = finite_kernel(Rational{Int}[4//5 1//5; 1//5 4//5], :s => states,
                              :z => [:neg, :pos])
        rp_obs = rollout_decision_pipeline(prior, nothing, pay_frogs; horizon=1,
                                           observations=obs_k)
        @test evsi(rp_obs) >= 0
        @test value_of_information(rp_obs).evsi == evsi(rp_obs)
    end

    @testset "D.2.1: Genuine unrolled multi-stage adaptive_pipeline" begin
        Q = Rational{Int}[10 0; 6 6]
        prob = DecisionProblem(PayoffTable([:harvest, :conserve], [:abundant, :scarce], Q),
                               [1 // 2, 1 // 2])
        exp_h = Experiment(Rational{Int}[4//5 1//5; 1//5 4//5]; signals=[:high, :low],
                           states=[:abundant, :scarce])
        T_h = Rational{Int}[3//5 1//5; 2//5 4//5]
        T_c = Rational{Int}[9//10 2//5; 1//10 3//5]
        fk_h = finite_kernel(T_h, :state => [:abundant, :scarce],
                             :state_next => [:abundant, :scarce])
        fk_c = finite_kernel(T_c, :state => [:abundant, :scarce],
                             :state_next => [:abundant, :scarce])

        ap1 = adaptive_pipeline(prob, [:harvest => exp_h]; horizon=1, discount=9 // 10,
                                transitions=[:harvest => fk_h, :conserve => fk_c])
        ap2 = adaptive_pipeline(prob, [:harvest => exp_h]; horizon=2, discount=9 // 10,
                                transitions=[:harvest => fk_h, :conserve => fk_c])
        ap3 = adaptive_pipeline(prob, [:harvest => exp_h]; horizon=3, discount=9 // 10,
                                transitions=[:harvest => fk_h, :conserve => fk_c])

        @test ap1.pipeline isa DecisionPipeline
        @test ap2.pipeline isa DecisionPipeline
        @test ap3.pipeline isa DecisionPipeline
        @test length(pipeline_boxes(ap1.pipeline)) == 4
        @test length(pipeline_boxes(ap2.pipeline)) == 8
        @test length(pipeline_boxes(ap3.pipeline)) == 12
        @test length(pipeline_boxes(ap1.pipeline)) < length(pipeline_boxes(ap2.pipeline)) <
              length(pipeline_boxes(ap3.pipeline))

        bnames2 = Set(b.name for b in pipeline_boxes(ap2.pipeline))
        @test issubset(Set([:state_1, :act_1, :obs_1, :transition_1, :util_1, :act_2,
                            :obs_2,
                            :util_2]), bnames2)
        wnames2 = Set(first.(pipeline_wires(ap2.pipeline)))
        @test issubset(Set([:state_1, :state_2, :act_1, :act_2, :obs_1, :obs_2]), wnames2)

        # Exact equivalence between unrolled pipeline strategy optimisation and Bellman active value!
        sol2 = solve_strategy_program(strategy_program(ap2.pipeline);
                                      optimizer=HiGHS.Optimizer)
        @test isapprox(sol2.value, Float64(ap2.result.active); atol=1e-7)

        # Also check signal_of = :next
        ap2_next = adaptive_pipeline(prob, [:harvest => exp_h]; horizon=2, discount=9 // 10,
                                     transitions=[:harvest => fk_h, :conserve => fk_c],
                                     signal_of=:next)
        sol2_next = solve_strategy_program(strategy_program(ap2_next.pipeline);
                                           optimizer=HiGHS.Optimizer)
        @test isapprox(sol2_next.value, Float64(ap2_next.result.active); atol=1e-7)
    end

    @testset "D.2.2: Catlab pushout/coproduct compose & otimes with α-renaming" begin
        A = :a => [:a1, :a2]
        B = :b => [:b1, :b2]
        C = :c => [:c1, :c2]
        H = :hidden => [:h1, :h2]
        K1 = Rational{Int}[4//5 1//5; 1//5 4//5]
        K2 = Rational{Int}[3//4 1//2; 1//4 1//2]

        # Both p1 (A -> B) and p2 (B -> C) use colliding internal box names (:step, :enc)
        # AND a colliding internal wire name (:hidden)!
        p1 = decision_pipeline(channel_box(:step, A, H, K1; error=1 // 20),
                               channel_box(:enc, H, B, K2; error=1 // 10),
                               utility_box(:u, B, [10, 30]);
                               inputs=[:a], outputs=[:b])
        p2 = decision_pipeline(channel_box(:step, B, H, K2; error=1 // 50),
                               channel_box(:enc, H, C, K1; error=1 // 25),
                               utility_box(:u, C, [5, 25]);
                               inputs=[:b], outputs=[:c])

        comp = compose(p1, p2)
        @test dom(comp) == FiniteSpace(FiniteAxis(:a, [:a1, :a2]))
        @test codom(comp) == FiniteSpace(FiniteAxis(:c, [:c1, :c2]))
        bnames = Set(b.name for b in pipeline_boxes(comp))
        @test :step_1 in bnames && :step_2 in bnames
        @test :enc_1 in bnames && :enc_2 in bnames
        @test :u_1 in bnames && :u_2 in bnames
        wnames = Set(first.(pipeline_wires(comp)))
        @test :a in wnames && :b in wnames && :c in wnames
        @test :hidden_1 in wnames && :hidden_2 in wnames
        # Compositional evaluation matches ValuedKernel composition identically!
        @test evaluate(comp) == compose(evaluate(p1), evaluate(p2))
        # Error budgets preserved across α-renaming
        @test sum(values(box_errors(comp))) == (1 // 20) + (1 // 10) + (1 // 50) + (1 // 25)
        @test total_error(comp) == (1 // 20) + (1 // 10) + (1 // 50) + (1 // 25)
        @test last(history(comp)).kind === :compose

        # Strict mode alpha_rename=false still throws PipelineStructureError
        @test_throws PipelineStructureError compose(p1, p2; alpha_rename=false)

        # Catlab coproduct otimes with disjoint interface wires but colliding internal boxes & wires
        D = :d => [:d1, :d2]
        E = :e => [:e1, :e2]
        q2 = decision_pipeline(channel_box(:step, D, H, K2; error=1 // 40),
                               channel_box(:enc, H, E, K1; error=1 // 20),
                               utility_box(:u, E, [2, 12]);
                               inputs=[:d], outputs=[:e])
        par = otimes(p1, q2)
        @test dom(par) == FiniteKernels.tensor_space(dom(p1), dom(q2))
        @test codom(par) == FiniteKernels.tensor_space(codom(p1), codom(q2))
        @test evaluate(par) == otimes(evaluate(p1), evaluate(q2))
        @test sum(values(box_errors(par))) == (1 // 20) + (1 // 10) + (1 // 40) + (1 // 20)
        @test total_error(par) == (1 // 20) + (1 // 10) + (1 // 40) + (1 // 20)
        @test last(history(par)).kind === :otimes
        @test_throws PipelineStructureError otimes(p1, q2; alpha_rename=false)
        # Interface collision in otimes ALWAYS throws even with alpha_rename=true
        @test_throws PipelineStructureError otimes(p1, p1)
    end

    @testset "D.2.3: First-class PipelineMorphism" begin
        A = :a => [:a1, :a2]
        B = :b => [:b1, :b2]
        C = :c => [:c1, :c2]
        D = :d => [:d1, :d2]
        K = Rational{Int}[3//4 1//4; 1//4 3//4]

        p1 = decision_pipeline(belief_box(:prior, A, [1 // 2, 1 // 2]; error=1 // 20),
                               channel_box(:c1, A, B, K; error=1 // 10); outputs=[:b])
        p2 = decision_pipeline(channel_box(:c2, B, C, K; error=1 // 25),
                               utility_box(:u2, C, [0, 100]); inputs=[:b], outputs=[:c])
        p3 = decision_pipeline(channel_box(:c3, C, D, K; error=1 // 50);
                               inputs=[:c], outputs=[:d])

        p12 = compose(p1, p2)
        p123 = compose(p12, p3)

        # Identity morphism & laws
        id1 = id_pipeline_morphism(p1)
        @test CDA.is_natural(id1.acset_map)
        @test dom(id1) == p1 && codom(id1) == p1
        @test preserves_fidelity(id1)

        # Canonical embeddings and composition
        m1 = pipeline_morphism(p1, p12)
        m2 = pipeline_morphism(p12, p123)
        @test CDA.is_natural(m1.acset_map) && CDA.is_natural(m2.acset_map)
        @test compose_morphisms(id1, m1) == m1
        @test compose_morphisms(m1, id_pipeline_morphism(p12)) == m1
        m12 = compose_morphisms(m1, m2)
        @test m12 == compose(m1, m2)
        @test m12 == pipeline_morphism(p1, p123)
        @test CDA.is_natural(m12.acset_map)
        @test preserves_fidelity(m1) && preserves_fidelity(m2) && preserves_fidelity(m12)

        # Understating error violates preserves_fidelity
        p12_under = with_error(p12, :c1 => 1 // 100)
        m_bad = pipeline_morphism(p1, p12_under)
        @test !preserves_fidelity(m_bad)

        # Coarse-graining / renaming morphism (with attribute maps)
        p1_ren = rename_boxes(rename_wires(p1, :a => :a_coarse, :b => :b_coarse),
                              :prior => :prior_c, :c1 => :c1_c)
        p1_ren_hi = with_error(p1_ren, :c1_c => 1 // 5)
        mr = pipeline_morphism(p1, p1_ren_hi;
                               box_map=[:prior => :prior_c, :c1 => :c1_c],
                               wire_map=[:a => :a_coarse, :b => :b_coarse])
        @test CDA.is_natural(mr.acset_map)
        @test preserves_fidelity(mr)
        @test CDA.is_natural(compose_morphisms(id1, mr).acset_map)

        # Non-natural ACSetTransformation is rejected
        bad_acset_map = CDA.ACSetTransformation((Wire=[2, 1], Box=[1, 2], InPort=[1],
                                                 OutPort=[1, 2]), p1.graph, p1.graph)
        @test_throws PipelineStructureError PipelineMorphism(p1, p1, bad_acset_map)
    end

    @testset "D.2.4: Wasserstein-1 fidelity bounds" begin
        # 1D ordered load/size grid: adjacent-bin shift
        grid = Rational{Int}[0, 1, 2, 3, 4, 5]
        u_lin = Rational{Int}[0, 10, 20, 30, 40, 50]
        p = Rational{Int}[1, 0, 0, 0, 0, 0]
        q = Rational{Int}[0, 1, 0, 0, 0, 0]

        w1 = wasserstein_distance(p, q, grid)
        @test w1 == 1 // 1 && w1 isa Rational
        L = lipschitz_constant(u_lin, grid)
        @test L == 10 // 1 && L isa Rational
        wb = wasserstein_fidelity_bound(p, q, u_lin, grid)
        actual_gap = abs(sum(p .* u_lin) - sum(q .* u_lin))
        tv_bound = (maximum(u_lin) - minimum(u_lin)) * total_variation(p, q)
        @test actual_gap == 10
        @test wb == 10
        @test actual_gap <= wb < tv_bound   # 10 < 50 (5x tighter than TV!)
        @test wasserstein_fidelity_bound(p, q, u_lin, grid; decision_loss=true) == 20 <
              decision_loss_bound(50, total_variation(p, q))

        # Exact agreement between 1D closed-form CDF and general finite-metric LP solver
        D1d = [abs(grid[i] - grid[j]) for i in eachindex(grid), j in eachindex(grid)]
        for _ in 1:15
            pr = rational_probabilities(rng, 6)
            qr = rational_probabilities(rng, 6)
            ur = Rational{Int}[rand(rng, -20:20) // 1 for _ in 1:6]
            w_cdf = wasserstein_distance(pr, qr, grid)
            w_lp = wasserstein_distance(pr, qr, D1d)
            @test w_cdf == w_lp
            @test lipschitz_constant(ur, grid) == lipschitz_constant(ur, D1d)
            @test abs(sum(pr .* ur) - sum(qr .* ur)) <=
                  wasserstein_fidelity_bound(pr, qr, ur, grid)
        end

        # Non-1D finite graph metric (4-cycle shortest path distance) + HiGHS parity
        D_cyc = Rational{Int}[0 1 2 1;
                              1 0 1 2;
                              2 1 0 1;
                              1 2 1 0]
        p4 = Rational{Int}[1 // 2, 0, 1 // 2, 0]
        q4 = Rational{Int}[0, 1 // 2, 0, 1 // 2]
        w_exact = wasserstein_distance(p4, q4, D_cyc)
        @test w_exact == 1 // 1
        @test isapprox(wasserstein_distance(Float64.(p4), Float64.(q4), Float64.(D_cyc);
                                            optimizer=HiGHS.Optimizer), 1.0; atol=1e-9)

        # FiniteBelief overload & ResilienceCore.CoarseningBound(:wasserstein) integration
        b1 = FiniteBelief([:b0, :b1, :b2, :b3, :b4, :b5], p)
        b2 = FiniteBelief([:b0, :b1, :b2, :b3, :b4, :b5], q)
        @test wasserstein_distance(b1, b2, grid) == 1 // 1
        cb_w = ResilienceCore.coarsening_bound(:ipm_fine, :ipm_coarse, 0.5;
                                               metric=:wasserstein)
        @test wasserstein_fidelity_bound(cb_w, u_lin, grid) == 5.0
        @test wasserstein_fidelity_bound(cb_w, u_lin, grid; decision_loss=true) == 10.0

        # Invalid metrics rejected
        @test_throws ArgumentError wasserstein_distance(p[1:3], q[1:3], [0, 2, 1])
        @test_throws ArgumentError wasserstein_distance([1 // 2, 1 // 2], [1 // 2, 1 // 2],
                                                        [0 1; 2 0])
        @test_throws ArgumentError wasserstein_distance([1 // 3, 1 // 3, 1 // 3],
                                                        [1 // 3, 1 // 3, 1 // 3],
                                                        [0 1 5; 1 0 1; 5 1 0])
    end

    @testset "D.2.5: Graded credal kernels" begin
        X1 = FiniteSpace(:x1, [:l, :h])
        Y1 = FiniteSpace(:y1, [:a, :b])
        X2 = FiniteSpace(:x2, [:u, :v])
        Y2 = FiniteSpace(:y2, [:c, :d])
        X3 = FiniteSpace(:x3, [:p, :q])
        Y3 = FiniteSpace(:y3, [:e, :f])

        g1a = FiniteKernel(X1, Y1, Rational{Int}[4//5 1//5; 1//5 4//5])
        g1b = FiniteKernel(X1, Y1, Rational{Int}[1//2 1//4; 1//2 3//4])
        g2a = FiniteKernel(X2, Y2, Rational{Int}[9//10 2//5; 1//10 3//5])
        g2b = FiniteKernel(X2, Y2, Rational{Int}[3//5 1//5; 2//5 4//5])
        g3a = FiniteKernel(X3, Y3, Rational{Int}[7//10 3//10; 3//10 7//10])
        g3b = FiniteKernel(X3, Y3, Rational{Int}[1//3 2//3; 2//3 1//3])

        k1 = GradedCredalKernel([g1a, g1b], :strongly_independent)
        k2 = GradedCredalKernel([g2a, g2b], :strongly_independent)
        k3 = GradedCredalKernel([g3a, g3b], :strongly_independent)
        @test k1 isa GradedCredalKernel{Rational{Int}}
        @test CREDAL_GRADES == (:independent, :strongly_independent, :epistemic_coupled)

        # Associativity of tensor_graded (and otimes)
        lhs = tensor_graded(tensor_graded(k1, k2), k3)
        rhs = tensor_graded(k1, tensor_graded(k2, k3))
        @test lhs == rhs
        @test otimes(k1, k2, k3) == lhs
        @test length(lhs.generators) == 8

        # Lower & upper expectation on credal states agree with CredalMonad algebras
        I0 = FiniteSpace()
        s1a = FiniteKernel(I0, Y1, Rational{Int}[3 // 4, 1 // 4])
        s1b = FiniteKernel(I0, Y1, Rational{Int}[1 // 4, 3 // 4])
        s2a = FiniteKernel(I0, Y2, Rational{Int}[4 // 5, 1 // 5])
        s2b = FiniteKernel(I0, Y2, Rational{Int}[1 // 5, 4 // 5])
        c1 = GradedCredalKernel([s1a, s1b], :strongly_independent)
        c2 = GradedCredalKernel([s2a, s2b], :strongly_independent)
        u1 = Rational{Int}[10, 40]
        u2 = Rational{Int}[5, 25]
        hull1 = CredalHull([FiniteDistribution([10, 40], [3 // 4, 1 // 4]),
                            FiniteDistribution([10, 40], [1 // 4, 3 // 4])])
        @test graded_lower_expectation(c1, u1) == LowerExpectationAlgebra()(hull1)
        @test graded_upper_expectation(c1, u1) == UpperExpectationAlgebra()(hull1)
        @test graded_lower_expectation(c1, -u1) == -graded_upper_expectation(c1, u1)

        # Separable utility additivity under strong independence
        u12 = vec([u1[i] + u2[j] for i in 1:2, j in 1:2])
        c12_ind = tensor_graded(c1, c2)
        @test graded_lower_expectation(c12_ind, u12) ==
              graded_lower_expectation(c1, u1) + graded_lower_expectation(c2, u2)
        @test graded_upper_expectation(c12_ind, u12) ==
              graded_upper_expectation(c1, u1) + graded_upper_expectation(c2, u2)

        # Epistemic coupling yields strictly tighter [lower, upper] bounds than strong independence
        # when scenario 1 has high-1/low-2 and scenario 2 has low-1/high-2
        c1_ep = GradedCredalKernel([s1a, s1b], :epistemic_coupled)
        c2_ep = GradedCredalKernel([s2b, s2a], :epistemic_coupled)
        c12_ep = tensor_graded(c1_ep, c2_ep)
        @test length(c12_ep.generators) == 2
        @test graded_lower_expectation(c12_ep, u12) > graded_lower_expectation(c12_ind, u12)
        @test graded_upper_expectation(c12_ep, u12) < graded_upper_expectation(c12_ind, u12)

        # Conditional kernel lower/upper expectations return vectors and respect ordering
        lo_v = graded_lower_expectation(k1, u1)
        hi_v = graded_upper_expectation(k1, u1)
        @test length(lo_v) == 2 && all(lo_v .<= hi_v)

        # Sequential compose_graded
        Z1 = FiniteSpace(:z1, [:m, :n])
        h1 = FiniteKernel(Y1, Z1, Rational{Int}[1//2 1//4; 1//2 3//4])
        h2 = FiniteKernel(Y1, Z1, Rational{Int}[4//5 1//5; 1//5 4//5])
        kc = GradedCredalKernel([h1, h2], :independent)
        comp_k = compose_graded(k1, kc)
        @test comp_k.grade === :strongly_independent && length(comp_k.generators) == 4
        @test compose(k1, kc) == comp_k

        # Grade mismatch refused
        @test_throws ArgumentError tensor_graded(c1_ep, c2)
        @test_throws ArgumentError GradedCredalKernel([g1a], :invalid_grade)
    end

    @testset "D.2.6: DAG-general fidelity bound" begin
        # 1. Single-utility chain: dag_fidelity_bound == fidelity_bound identically
        s1 = :s1 => [:a, :b]
        m1 = :m1 => [:x, :y]
        a1 = :a1 => [:u, :v]
        K = Rational{Int}[4//5 1//5; 1//5 4//5]
        chain = decision_pipeline(belief_box(:p1, s1, [1 // 2, 1 // 2]; error=1 // 20),
                                  channel_box(:c1, s1, m1, K; error=1 // 10),
                                  policy_box(:d1, (), a1),
                                  utility_box(:u1, (a1, m1), [0 100; 20 80]))
        @test dag_fidelity_bound(chain) == fidelity_bound(chain) ==
              2 * 100 * (1 // 20 + 1 // 10)

        # 2. Parallel independent branches (otimes): dag_fidelity_bound strictly tighter!
        s2 = :s2 => [:a, :b]
        m2 = :m2 => [:x, :y]
        a2 = :a2 => [:u, :v]
        branch1 = decision_pipeline(belief_box(:p1, s1, [1 // 2, 1 // 2]; error=1 // 10),
                                    channel_box(:c1, s1, m1, K; error=1 // 10),
                                    utility_box(:u1, m1, [0, 10]))
        branch2 = decision_pipeline(belief_box(:p2, s2, [1 // 2, 1 // 2]; error=0),
                                    channel_box(:c2, s2, m2, K; error=1 // 100),
                                    utility_box(:u2, m2, [0, 1000]))
        par = otimes(branch1, branch2)
        @test dag_fidelity_bound(par) ==
              dag_fidelity_bound(branch1) + dag_fidelity_bound(branch2)
        @test dag_fidelity_bound(par) == 2 * 10 * (1 // 5) + 2 * 1000 * (1 // 100)
        @test fidelity_bound(par) == 2 * 1010 * (1 // 5 + 1 // 100)
        @test dag_fidelity_bound(par) < fidelity_bound(par)

        # 3. Empirical soundness on perturbed parallel decision branches
        for _ in 1:15
            K1 = rational_kernel(rng, 2, 2)
            K2 = rational_kernel(rng, 2, 2)
            K1p = (9 // 10) .* K1 .+ (1 // 10) .* rational_kernel(rng, 2, 2)
            K2p = (19 // 20) .* K2 .+ (1 // 20) .* rational_kernel(rng, 2, 2)
            ε1 = kernel_distance(K1, K1p)
            ε2 = kernel_distance(K2, K2p)
            function build_par(A1, A2)
                return otimes(decision_pipeline(belief_box(:p1, s1, [1 // 2, 1 // 2]),
                                                channel_box(:c1, s1, m1, A1),
                                                utility_box(:u1, m1, [0, 10])),
                              decision_pipeline(belief_box(:p2, s2, [1 // 2, 1 // 2]),
                                                channel_box(:c2, s2, m2, A2),
                                                utility_box(:u2, m2, [0, 200])))
            end
            true_p = build_par(K1, K2)
            approx_p = with_error(build_par(K1p, K2p), :c1 => ε1, :c2 => ε2)
            @test abs(pipeline_value(true_p) - pipeline_value(approx_p)) <=
                  dag_fidelity_bound(approx_p) / 2
            @test dag_fidelity_bound(approx_p) <= fidelity_bound(approx_p)
        end

        # 4. Utility range override and no-utility pipeline
        @test dag_fidelity_bound(decision_pipeline(belief_box(:p, s1, [1 // 2, 1 // 2]))) ==
              0
        @test dag_fidelity_bound(par; utility_range=Dict(:u1 => 20, :u2 => 500)) ==
              2 * 20 * (1 // 5) + 2 * 500 * (1 // 100)
    end

    if _HAS_CHYTRIDIOMYCOSIS
        @testset "Live Chytridiomycosis integration (Bridges 3 & 4)" begin
            # Bridge 4: live occupancy FiniteKernels -> observation_pipeline -> EVSI & deficiency witness
            k1 = Chytridiomycosis.occupancy_observation_kernel(3 // 5, 1)
            k3 = Chytridiomycosis.occupancy_observation_kernel(3 // 5, 3)
            prior = FiniteBelief([:unoccupied, :occupied], [1 // 2, 1 // 2])
            payoff = PayoffTable([:monitor, :treat], [:unoccupied, :occupied],
                                 Rational{Int}[100 10; 70 75])
            p1 = observation_pipeline(prior, k1, payoff)
            p3 = observation_pipeline(prior, k3, payoff)
            @test evsi(p3) > evsi(p1) > 0
            buf = IOBuffer()
            export_deficiency_lower_bound_witness(buf, observation_experiment(p1),
                                                  observation_experiment(p3))
            doc = JSON.parse(String(take!(buf)))
            @test doc["schema"] == DEFICIENCY_WITNESS_SCHEMA

            # Bridge 4: live Wilber 2022 outbreak HMM FiniteKernel -> observation_pipeline -> policy cert
            kw = Chytridiomycosis.hmm_observation_kernel(:wilber2022; n_swabs=4,
                                                         cutoff=1 // 4)
            prior_w = FiniteBelief([:U, :LP, :HP, :E], [1 // 4, 1 // 4, 1 // 4, 1 // 4])
            pay_w = PayoffTable([:wait, :intervene], [:U, :LP, :HP, :E],
                                Rational{Int}[100 60 10 0; 85 80 55 0])
            pw = observation_pipeline(prior_w, kw, pay_w)
            @test evsi(pw) >= 0
            pbuf = IOBuffer()
            export_policy_certificate(pbuf, pw)
            @test JSON.parse(String(take!(pbuf)))["schema"] == POLICY_CERTIFICATE_SCHEMA

            # Bridge 3: live NestedChytridProblem model_coarsening_bound -> with_error -> fidelity_bound
            ps = Chytridiomycosis.SchmidtParameters(:schmidt2017)
            b_ch = Chytridiomycosis.model_coarsening_bound(ps,
                                                           Chytridiomycosis.ChytridBiology(;
                                                                                           latent=true,
                                                                                           load=true,
                                                                                           environment=true),
                                                           Chytridiomycosis.ChytridBiology();
                                                           tspan=(0.0, 5.0))
            st = :state => [:clear, :infected]
            act = :action => [:wait, :treat]
            out = :outcome => [:low, :high]
            T = reshape(Rational{Int}[4//5 1//5 1//2 1//2; 1//5 4//5 1//2 1//2], 2, 2, 2)
            dp = decision_pipeline(belief_box(:prior, st, [1 // 2, 1 // 2]),
                                   policy_box(:mgr, (), act),
                                   consequence_box(:dynamics, (act, st), out, T),
                                   utility_box(:frogs, out, [0, 100]))
            dp_err = with_error(dp, :dynamics, b_ch)
            @test fidelity_bound(dp_err) ≈ 2 * 100 * b_ch.error_bound
            @test dag_fidelity_bound(dp_err) ≈ fidelity_bound(dp_err)
        end
    end
end
