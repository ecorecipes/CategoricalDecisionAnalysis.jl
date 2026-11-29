# Phase-5 Categorical & Lean extensions:
# - S3 multi-objective Pareto-front composition (`ParetoComposition.lean`)
# - C4 CARA transported algebra & flat backward induction (`TransportedAlgebra.lean`)
# - Arbitrary-horizon (N = 3) flat backward induction (`MultiStageFlat.lean`)
# - T13b committed Γ-maximin randomised policies vs. dilation (`Commitment.lean`)
# - Track-3/4 categorical bridges: `adaptive_pipeline`, `waiting_pipeline`, `scenario_pipeline`

@testset "Phase-5 extensions" begin
    rng = Xoshiro(20261128)

    @testset "Pareto-front composition (S3)" begin
        # External stability, idempotence, exact rationals, positive scalarisation membership
        pts = [[3 // 1, 1 // 1], [2 // 1, 2 // 1], [1 // 1, 3 // 1], [2 // 1, 1 // 1],
               [1 // 1, 1 // 1], [2 // 1, 2 // 1]]
        F = pareto_frontier(pts; labels=[:a, :b, :c, :dom1, :dom2, :dup],
                            objectives=[:frogs, :budget])
        @test F isa ParetoFrontValue
        @test F.objectives == [:frogs, :budget]
        @test length(F) == 3
        @test Set(F.points) == Set([[3 // 1, 1 // 1], [2 // 1, 2 // 1], [1 // 1, 3 // 1]])
        @test F.labels == [:a, :b, :c]
        @test pareto_frontier(F) == F
        # Positive linear scalarisation maximiser always lies on the Pareto front
        for w in ([1 // 1, 1 // 1], [5 // 1, 1 // 1], [1 // 1, 4 // 1], [2 // 3, 7 // 5])
            scores = [sum(w .* pt) for pt in pts]
            best = maximum(scores)
            for (pt, s) in zip(pts, scores)
                s == best && @test pt in F.points
            end
        end

        # S3: pareto_sum commutes with pareto_frontier (paretoFilter_minkowskiSum_eq)
        for _ in 1:15
            A_pts = [[rand(rng, -5:5) // 2, rand(rng, -5:5) // 2, rand(rng, -5:5) // 2]
                     for _ in 1:6]
            B_pts = [[rand(rng, -5:5) // 2, rand(rng, -5:5) // 2, rand(rng, -5:5) // 2]
                     for _ in 1:6]
            FA = pareto_frontier(A_pts; objectives=[:o1, :o2, :o3])
            FB = pareto_frontier(B_pts; objectives=[:o1, :o2, :o3])
            composed = pareto_sum(FA, FB)
            global_pts = [a .+ b for a in A_pts for b in B_pts]
            global_front = pareto_frontier(global_pts; objectives=[:o1, :o2, :o3])
            @test composed == global_front
        end

        # S3: pareto_pullback commutes with pareto_frontier (paretoFilter_weightedMinkowski_eq)
        for _ in 1:10
            # Include a zero-weight branch on half the trials
            K = Rational{Int}[1//2 1//3 0//1; 1//2 2//3 1//1; 0//1 0//1 0//1]
            raw_branches = [[[rand(rng, -4:4) // 1, rand(rng, -4:4) // 1] for _ in 1:5]
                            for _ in 1:3]
            fronts = [pareto_frontier(b; objectives=[:u, :v]) for b in raw_branches]
            pulled = pareto_pullback(K, fronts)
            @test length(pulled) == 3
            for x in 1:3
                exhaustive = [K[1, x] .* a .+ K[2, x] .* b .+ K[3, x] .* c
                              for a in raw_branches[1]
                              for b in raw_branches[2]
                              for c in raw_branches[3]]
                @test pulled[x] == pareto_frontier(exhaustive; objectives=[:u, :v])
            end
            # FiniteKernel method matches matrix method identically
            fk = finite_kernel(K, :x => [:x1, :x2, :x3], :y => [:y1, :y2, :y3])
            @test pareto_pullback(fk, fronts) == pulled
        end

        # S3: open_pareto_front & pareto_compose agree identically with global enumeration
        # on two-stage open pipelines!
        s0 = :s0 => [:low, :high]
        a1 = :a1 => [:wait, :treat]
        s1 = :s1 => [:clear, :infected]
        a2 = :a2 => [:monitor, :cull]
        # Stage 1: s0 -> s1, with open policy a1(s0) and two additive objectives (:frogs_1, :effort_1)
        trans1 = Rational{Int}[4//5 3//5 1//5 1//2; 1//5 2//5 4//5 1//2]
        trans1_3d = reshape(trans1, 2, 2, 2)  # (s1, a1, s0)
        p1 = decision_pipeline(policy_box(:d1, s0, a1),
                               consequence_box(:dyn1, (a1, s0), s1, trans1_3d),
                               utility_box(:frogs_1, (a1, s0), [10 4; 8 7]),
                               utility_box(:effort_1, (a1, s0), [0 0; -3 -4]);
                               inputs=[:s0], outputs=[:s1])
        # Stage 2: s1 -> (), with open policy a2(s1) and two additive objectives (:frogs_2, :effort_2)
        p2 = decision_pipeline(policy_box(:d2, s1, a2),
                               utility_box(:frogs_2, (a2, s1), [12 2; 9 8]),
                               utility_box(:effort_2, (a2, s1), [0 0; -2 -5]);
                               inputs=[:s1], outputs=Symbol[])

        objs = [:frogs => (:frogs_1, :frogs_2), :effort => (:effort_1, :effort_2)]
        res_comp = pareto_compose(p1, p2; objectives=objs)
        res_full = open_pareto_front(compose(p1, p2); objectives=objs)
        @test res_comp.inputs == res_full.inputs
        @test res_comp.objectives == [:frogs, :effort]
        @test res_comp.fronts == res_full.fronts
        # Default pairing when objectives === nothing
        res_default = pareto_compose(p1, p2)
        @test res_default.objectives == [:frogs_1, :effort_1]
        @test [f.points for f in res_default.fronts] == [f.points for f in res_full.fronts]

        # Closed pipeline with belief box composed before stage 2
        p1_closed = decision_pipeline(belief_box(:prior, s0, [3 // 5, 2 // 5]),
                                      policy_box(:d1, (), a1),
                                      consequence_box(:dyn1, (a1, s0), s1, trans1_3d),
                                      utility_box(:frogs_1, (a1, s0), [10 4; 8 7]),
                                      utility_box(:effort_1, (a1, s0), [0 0; -3 -4]);
                                      outputs=[:s1])
        @test pareto_compose(p1_closed, p2; objectives=objs).fronts ==
              open_pareto_front(compose(p1_closed, p2); objectives=objs).fronts

        # Error checks: blind second-stage policy refused; mismatched interface refused
        p2_blind = decision_pipeline(policy_box(:d2, (), a2),
                                     utility_box(:frogs_2, (a2, s1), [12 2; 9 8]),
                                     utility_box(:effort_2, (a2, s1), [0 0; -2 -5]);
                                     inputs=[:s1], outputs=Symbol[])
        @test_throws PipelineStructureError pareto_compose(p1, p2_blind; objectives=objs)
        @test_throws WireMismatchError pareto_compose(p1,
                                                      rename_wires(p2, :s1 => :wrong);
                                                      objectives=objs)
    end

    @testset "CARA transported algebra (C4)" begin
        r = 0.25
        α = cara_algebra(r)
        @test α isa TransportedAlgebra
        @test is_algebra(α)
        @test is_monotone(α)
        @test is_translation_equivariant(α)
        @test admits_backward_induction(α)
        @test backward_induction_class(α) === :flat

        # structure_map on ExponentialUtility and LinearUtility
        u_exp = ExponentialUtility(:frogs; risk_aversion=r)
        α_u = structure_map(u_exp)
        @test is_algebra(α_u) && is_translation_equivariant(α_u) &&
              admits_backward_induction(α_u)
        u_scaled = ExponentialUtility(:frogs; risk_aversion=r, worst=0, best=10)
        @test is_algebra(structure_map(u_scaled)) &&
              !is_translation_equivariant(structure_map(u_scaled))
        @test structure_map(LinearUtility(:frogs)) == ExpectationAlgebra()
        @test is_translation_equivariant(structure_map(LinearUtility(:frogs; worst=0,
                                                                     best=10)))

        # Unit & Eilenberg-Moore multiplication laws (caraCE_pure, caraCE_bind)
        for x in (-4.0, 0.0, 3.5, 10.0)
            @test isapprox(algebra_unit_defect(α, x), 0.0; atol=1e-12)
        end
        for _ in 1:15
            inner1 = FiniteDistribution([rand(rng) * 5, rand(rng) * 5], [0.3, 0.7])
            inner2 = FiniteDistribution([rand(rng) * 5, rand(rng) * 5, rand(rng) * 5],
                                        [0.2, 0.5, 0.3])
            mm = FiniteDistribution([inner1, inner2], [0.4, 0.6])
            @test isapprox(algebra_multiplication_defect(α, mm), 0.0; atol=1e-12)
            # Matches DecisionAnalysis.certainty_equivalent(ExponentialUtility)
            @test isapprox(α(inner1),
                           certainty_equivalent(u_exp, inner1.outcomes;
                                                weights=inner1.probabilities); atol=1e-12)
            # Translation equivariance: α(c + X) == c + α(X)
            c = 2.5
            shifted = monad_map(DistributionMonad(), x -> x + c, inner1)
            @test isapprox(α(shifted), c + α(inner1); atol=1e-12)
        end

        # Two-stage CARA sequential problem: backward_induction matches flat exhaustive search
        # (`cara_twoStage_flat_eq_nested`, `cara_twoStage_backward_optimal`)
        prob = SequentialProblem([DecisionStage(:a1, [:safe, :risky]),
                                  ChanceStage(:x1, [:good, :bad],
                                              h -> h[1] === :safe ?
                                                   FiniteDistribution([:good, :bad],
                                                                      [0.6, 0.4]) :
                                                   FiniteDistribution([:good, :bad],
                                                                      [0.5, 0.5])),
                                  DecisionStage(:a2, [:hold, :act]),
                                  ChanceStage(:x2, [:up, :down],
                                              h -> h[3] === :hold ?
                                                   FiniteDistribution([:up, :down],
                                                                      [0.7, 0.3]) :
                                                   FiniteDistribution([:up, :down],
                                                                      [0.4, 0.6]))],
                                 function (h)
                                     r1 = h[1] === :safe ? (h[2] === :good ? 3.0 : 1.0) :
                                          (h[2] === :good ? 6.0 : -1.0)
                                     r2 = h[3] === :hold ? (h[4] === :up ? 2.0 : 0.0) :
                                          (h[4] === :up ? 5.0 : -2.0)
                                     return r1 + r2
                                 end)
        bi = backward_induction(prob, α)
        ex = policy_search(prob, α)
        @test isapprox(bi.value, ex.value; atol=1e-12)
        @test isapprox(policy_value(prob, bi.policy, α), ex.value; atol=1e-12)
    end

    @testset "arbitrary-horizon flat backward induction (N = 3)" begin
        # 3-stage stochastic and worst-case Markov problems (exact mirror of MultiStageFlat.lean)
        prob_d = SequentialProblem([DecisionStage(:d1, [:a, :b]),
                                    ChanceStage(:c1, [:l, :h],
                                                h -> h[1] === :a ?
                                                     FiniteDistribution([:l, :h],
                                                                        [1 // 3, 2 // 3]) :
                                                     FiniteDistribution([:l, :h],
                                                                        [3 // 4, 1 // 4])),
                                    DecisionStage(:d2, [:x, :y]),
                                    ChanceStage(:c2, [:l, :h],
                                                h -> h[3] === :x ?
                                                     FiniteDistribution([:l, :h],
                                                                        [1 // 2, 1 // 2]) :
                                                     FiniteDistribution([:l, :h],
                                                                        [1 // 5, 4 // 5])),
                                    DecisionStage(:d3, [:u, :v]),
                                    ChanceStage(:c3, [:l, :h],
                                                h -> h[5] === :u ?
                                                     FiniteDistribution([:l, :h],
                                                                        [2 // 5, 3 // 5]) :
                                                     FiniteDistribution([:l, :h],
                                                                        [4 // 5, 1 // 5]))],
                                   h -> (h[1] === :a ? 2 : 3) * (h[2] === :h ? 2 : 1) +
                                        (h[3] === :x ? 1 : 4) * (h[4] === :h ? 3 : 0) +
                                        (h[5] === :u ? 5 : 2) * (h[6] === :h ? 2 : 1))
        bi_d = backward_induction(prob_d, ExpectationAlgebra())
        @test policy_value(prob_d, bi_d.policy, ExpectationAlgebra()) == bi_d.value
        markov_policies = [Dict(h => (length(h) == 0 ? a1 :
                                      length(h) == 2 ? (h[2] === :l ? p2l : p2h) :
                                      (h[4] === :l ? p3l : p3h)) for h in keys(bi_d.policy))
                           for a1 in (:a, :b)
                           for p2l in (:x, :y), p2h in (:x, :y)
                           for p3l in (:u, :v), p3h in (:u, :v)]
        @test maximum(policy_value(prob_d, pol, ExpectationAlgebra())
                      for pol in markov_policies) == bi_d.value

        prob_p = SequentialProblem(PowersetMonad(),
                                   [DecisionStage(:d1, [:a, :b]),
                                    ChanceStage(:c1, [:l, :h], FiniteSubset([:l, :h])),
                                    DecisionStage(:d2, [:x, :y]),
                                    ChanceStage(:c2, [:l, :h], FiniteSubset([:l, :h])),
                                    DecisionStage(:d3, [:u, :v]),
                                    ChanceStage(:c3, [:l, :h], FiniteSubset([:l, :h]))],
                                   h -> (h[1] === :a ? 2 : 3) * (h[2] === :h ? 2 : 1) +
                                        (h[3] === :x ? 1 : 4) * (h[4] === :h ? 3 : 0) +
                                        (h[5] === :u ? 5 : 2) * (h[6] === :h ? 2 : 1))
        bi_p = backward_induction(prob_p, InfimumAlgebra())
        @test policy_value(prob_p, bi_p.policy, InfimumAlgebra()) == bi_p.value
        @test maximum(policy_value(prob_p, pol, InfimumAlgebra())
                      for pol in markov_policies) == bi_p.value

        # Also compare backward_induction against exhaustive history-dependent policy_search
        # on a 3-decision stochastic problem
        prob_3d = SequentialProblem([DecisionStage(:d1, [:a, :b]),
                                     ChanceStage(:c1, [:l, :h],
                                                 h -> h[1] === :a ?
                                                      FiniteDistribution([:l, :h],
                                                                         [1 // 3, 2 // 3]) :
                                                      FiniteDistribution([:l, :h],
                                                                         [3 // 4, 1 // 4])),
                                     DecisionStage(:d2, [:x, :y]),
                                     DecisionStage(:d3, [:u, :v]),
                                     ChanceStage(:c3, [:l, :h],
                                                 h -> h[4] === :u ?
                                                      FiniteDistribution([:l, :h],
                                                                         [2 // 5, 3 // 5]) :
                                                      FiniteDistribution([:l, :h],
                                                                         [4 // 5, 1 // 5]))],
                                    h -> (h[1] === :a ? 2 : 3) * (h[2] === :h ? 2 : 1) +
                                         (h[3] === :x ? 1 : 4) +
                                         (h[4] === :u ? 5 : 2) * (h[5] === :h ? 2 : 1))
        @test backward_induction(prob_3d, ExpectationAlgebra()).value ==
              policy_search(prob_3d, ExpectationAlgebra()).value
    end

    @testset "committed Γ-maximin (T13b vs. dilation T13)" begin
        # Exact Lean dilation instance (`DecisionAnalysisProofs/Finite/Dilation.lean` & `Commitment.lean`)
        Q = Rational{Int}[-1 6//5 -1 6//5; 6//5 -1 6//5 -1; 0 0 0 0]
        P = CredalSet([:x0y0, :x1y0, :x0y1, :x1y1],
                      [Rational{Int}[1 // 2, 1 // 2, 0, 0],
                       Rational{Int}[0, 0, 1 // 2, 1 // 2]])
        prob = DecisionProblem(PayoffTable([:bet1, :bet0, :abstain],
                                           [:x0y0, :x1y0, :x0y1, :x1y1], Q), P)
        e = Experiment(Rational{Int}[1 0 0 1; 0 1 1 0]; signals=[:same, :diff],
                       states=[:x0y0, :x1y0, :x0y1, :x1y1])
        # Without commitment: negative robust EVSI = -1//10 (dilation)
        uncomm = robust_evsi(prob, e)
        @test uncomm.act_now == 1 // 10
        @test uncomm.informed == 0
        @test uncomm.value == -1 // 10
        # With ex ante commitment to a randomised policy: nonnegativity & no loss
        comm = committed_robust_evsi(prob, e)
        @test comm.exact
        @test comm.act_now_pure == 1 // 10
        @test comm.act_now == 1 // 10
        @test comm.informed >= comm.act_now
        @test comm.value >= 0
        @test comm.gain_over_pure >= 0
        @test all(>=(0), comm.policy)
        @test all(isone, sum(comm.policy; dims=1))

        # Blackwell monotonicity under garbling on random exact rational credal problems
        for _ in 1:15
            Q_r = Rational{Int}[rand(rng, -5:5) // 1 for _ in 1:3, _ in 1:3]
            ps = [rational_probabilities(rng, 3) for _ in 1:3]
            pr = DecisionProblem(PayoffTable(Q_r), CredalSet(ps))
            L = rational_kernel(rng, 3, 3)
            G = rational_kernel(rng, 2, 3)
            e1 = Experiment(L)
            e2 = garble(e1, G)
            c1 = committed_robust_evsi(pr, e1)
            c2 = committed_robust_evsi(pr, e2)
            @test c1.exact && c2.exact
            @test c1.value >= 0 && c2.value >= 0
            @test c2.informed <= c1.informed
            @test c2.value <= c1.value
        end
        # ScenarioSet refused
        scen_prob = DecisionProblem(PayoffTable([1 0; 0 1]), ScenarioSet([:s1, :s2]))
        @test_throws BeliefFormError committed_gamma_maximin_model(scen_prob,
                                                                   Experiment([1 0; 0 1]))
    end

    @testset "Track-3/4 categorical bridges" begin
        # 1. adaptive_pipeline with FiniteKernel, ResilienceCore.MarkovKernel, and matrix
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
        ap = adaptive_pipeline(prob, [:harvest => exp_h]; horizon=2, discount=9 // 10,
                               transitions=[:harvest => fk_h, :conserve => fk_c])
        am = adaptive_management(prob, [:harvest => exp_h]; horizon=2, discount=9 // 10,
                                 transitions=[:harvest => T_h, :conserve => T_c])
        @test ap.result.active == am.active
        @test ap.result.passive == am.passive
        @test ap.result.no_learning <= ap.result.passive <= ap.result.active <=
              ap.result.perfect
        @test ap.experiment_kernels isa Vector
        @test ap.transition_kernels[1].second isa FiniteKernel
        # ResilienceCore.MarkovKernel (row-stochastic!) bridge
        mk = CDA.ResilienceCore.MarkovKernel(Float64.(transpose(T_h)))
        ap_mk = adaptive_pipeline(prob, exp_h; horizon=2, transitions=mk)
        am_mk = adaptive_management(prob, exp_h; horizon=2, transitions=Float64.(T_h))
        @test isapprox(ap_mk.result.active, am_mk.active; atol=1e-12)

        # 2. waiting_pipeline matches DecisionAnalysis.value_of_waiting identically
        now_tbl = PayoffTable([:none, :cull], [:mild, :severe], [0 -100; -30 -30])
        late_tbl = PayoffTable([:none, :cull], [:mild, :severe], [0 -100; -40 -55])
        w_prob = DecisionProblem(now_tbl, [3 // 5, 2 // 5]; baseline=:none)
        w_exp = Experiment([1 0; 0 1]; signals=[:mild, :severe], states=[:mild, :severe])
        wp = waiting_pipeline(w_prob, late_tbl, w_exp)
        w_ref = value_of_waiting(w_prob, late_tbl, w_exp)
        @test wp.value == w_ref.value == 8 // 1
        @test wp.wait == w_ref.wait == true
        @test wp.delay_cost == w_ref.delay_cost == 10 // 1
        @test wp.evsi_delayed == w_ref.evsi_delayed == 18 // 1
        @test wp.evsi_now == w_ref.evsi_now == 18 // 1
        @test wp.policy == w_ref.policy
        @test wp.now_pipeline isa DecisionPipeline
        @test wp.wait_pipeline isa DecisionPipeline
        @test value_with_information(wp.wait_pipeline) == wp.waiting_value

        # 3. scenario_pipeline for unprobabilised (PowersetMonad) and weighted (DistributionMonad)
        d_unw = ScenarioDesign(decision_axis(:mgmt, [:none, :treat]),
                               uncertainty_axis(:climate, [:cool, :warm]);
                               purpose=:value_of_information)
        runs = [(; draw=s, action=a, replicate=1,
                 frogs=(a === :none ? (s === :cool ? 90 : 20) : (s === :cool ? 70 : 60)))
                for s in (:cool, :warm) for a in (:none, :treat)]
        ot = OutcomeTable(runs; outcomes=[:frogs])
        sp_unw = scenario_pipeline(d_unw, ot, IndividualsUtility(:frogs); baseline=:none)
        @test sp_unw.monad == PowersetMonad()
        @test sp_unw.pipeline isa DecisionPipeline
        @test decide(sp_unw.pipeline, Maximin()).chosen ==
              decide(sp_unw.problem, Maximin()).chosen
        @test decide(sp_unw.pipeline, MinimaxRegret()).chosen ==
              decide(sp_unw.problem, MinimaxRegret()).chosen

        d_w = ScenarioDesign(decision_axis(:mgmt, [:none, :treat]),
                             uncertainty_axis(:climate, [:cool, :warm];
                                              weights=[7 // 10, 3 // 10]);
                             purpose=:value_of_information)
        sp_w = scenario_pipeline(d_w, ot, IndividualsUtility(:frogs); baseline=:none)
        @test sp_w.monad == DistributionMonad()
        @test evpi(sp_w.pipeline) == evpi(sp_w.problem)
        @test act_now_value(sp_w.pipeline) == act_now_value(sp_w.problem)
    end
end
