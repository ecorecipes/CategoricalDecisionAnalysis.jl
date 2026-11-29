using BayesianNetworks: BayesianNetworks
using Dates: DateTime

@testset "pipeline provenance history and card" begin
    rng = Xoshiro(20261131)

    @testset "PipelineEvent equality and hash ignore wall-clock time" begin
        t1 = DateTime(2026, 1, 1, 9, 0, 0)
        t2 = DateTime(2026, 11, 29, 17, 45, 0)
        e1 = PipelineEvent(:replace_box, :model, [:action, :state]; error_bound=1 // 10,
                           note="emulator swap", time=t1)
        e2 = PipelineEvent(:replace_box, :model, [:action, :state]; error_bound=0.1,
                           note="emulator swap", time=t2)
        e3 = PipelineEvent(:replace_box, :model, [:action, :state], 0.1, "emulator swap",
                           t2)
        @test e1 == e2 == e3
        @test hash(e1) == hash(e2) == hash(e3)
        @test e1.time == t1 && e2.time == t2
        @test e1.error_bound === 0.1
        @test e1 != PipelineEvent(:with_error, :model, [:action, :state]; error_bound=0.1,
                                  note="emulator swap", time=t1)
        @test e1 != PipelineEvent(:replace_box, :other, [:action, :state]; error_bound=0.1,
                                  note="emulator swap", time=t1)
        @test e1 != PipelineEvent(:replace_box, :model, [:action]; error_bound=0.1,
                                  note="emulator swap", time=t1)
        @test e1 != PipelineEvent(:replace_box, :model, [:action, :state]; error_bound=0.2,
                                  note="emulator swap", time=t1)
        @test e1 != PipelineEvent(:replace_box, :model, [:action, :state];
                                  error_bound=nothing, note="emulator swap", time=t1)
        @test e1 != PipelineEvent(:replace_box, :model, [:action, :state]; error_bound=0.1,
                                  note="other", time=t1)
        @test occursin("PipelineEvent(:replace_box, :model", sprint(show, e1))
        @test occursin("error_bound=0.1", sprint(show, e1))
        @test occursin("emulator swap", sprint(show, e1))
    end

    @testset "history extends BayesianNetworks.history without clash" begin
        @test CDA.history === BayesianNetworks.history
        @test CDA.history === CID.history
        @test :history in names(CDA)
        @test :PipelineEvent in names(CDA)
        @test :pipeline_card in names(CDA)
    end

    @testset "all seven pipeline operations record events" begin
        x = random_pieces(rng)

        # 1. decision_pipeline (:build)
        p = closed_pipeline(x)
        @test length(history(p)) == 1
        @test history(p)[1].kind === :build
        @test history(p)[1].target === :pipeline
        @test history(p)[1].inputs ==
              [:prior, :survey, :manager, :model, :animals, :handling]
        @test history(p)[1].error_bound === nothing

        # Immutability: mutating the returned vector does not affect `p`.
        hcopy = history(p)
        push!(hcopy, PipelineEvent(:build, :fake))
        @test length(history(p)) == 1

        # 2. bind_policy (:bind_policy)
        bound = bind_policy(p, :manager => [:none, :treat])
        @test [e.kind for e in history(bound)] == [:build, :bind_policy]
        @test last(history(bound)).target === :manager
        @test last(history(bound)).inputs == [:signal]
        @test last(history(bound)).note == "bound"
        @test length(history(p)) == 1

        reopened = bind_policy(bound, :manager => nothing)
        @test [e.kind for e in history(reopened)] == [:build, :bind_policy, :bind_policy]
        @test last(history(reopened)).note == "unbound"

        # 3. replace_box (:replace_box)
        L′ = (9 // 10) .* x.L .+ (1 // 10) .* rational_kernel(rng, 2, 3)
        ε = kernel_distance(x.L, L′)
        replaced = replace_box(p, :survey, L′; error=ε)
        @test [e.kind for e in history(replaced)] == [:build, :replace_box]
        ev_rep = last(history(replaced))
        @test ev_rep.target === :survey
        @test ev_rep.inputs == [:state]
        @test ev_rep.error_bound == Float64(ε)

        replaced_no_err = replace_box(p, :survey, L′)
        @test last(history(replaced_no_err)).error_bound === nothing

        # 4. with_error (:with_error)
        errored = with_error(p, :survey => 1 // 20, :model => 1 // 10)
        @test [e.kind for e in history(errored)] == [:build, :with_error, :with_error]
        @test history(errored)[2].target === :survey
        @test history(errored)[2].error_bound == 0.05
        @test history(errored)[3].target === :model
        @test history(errored)[3].error_bound == 0.1

        # 5. intervene (:intervene)
        cut_p = intervene(p, :signal => :z1)
        @test [e.kind for e in history(cut_p)] == [:build, :intervene]
        @test last(history(cut_p)).target === :signal
        @test last(history(cut_p)).inputs == [:survey]
        @test occursin("survey", last(history(cut_p)).note)

        open_m = decision_pipeline(belief_box(:prior, TH, x.prior),
                                   consequence_box(:model, (AA, TH), YY, x.consequence),
                                   utility_box(:animals, YY, x.u_outcome))
        plugged = intervene(open_m, :action => :treat, :state => :t1)
        @test [e.kind for e in history(plugged)] == [:build, :intervene, :intervene]
        @test history(plugged)[2].target === :action && isempty(history(plugged)[2].inputs)
        @test history(plugged)[3].target === :state &&
              history(plugged)[3].inputs == [:prior]

        # 6. compose (:compose)
        p1 = decision_pipeline(belief_box(:prior, TH, x.prior),
                               channel_box(:survey, TH, ZZ, x.L);
                               outputs=[:state, :signal])
        p2 = decision_pipeline(policy_box(:manager, ZZ, AA, [:none, :treat]),
                               consequence_box(:model, (AA, TH), YY, x.consequence),
                               utility_box(:animals, YY, x.u_outcome);
                               inputs=[:state, :signal], outputs=[:outcome])
        p3 = decision_pipeline(channel_box(:reporting, YY, WW, x.report),
                               utility_box(:credit, WW, x.u_report); outputs=[:report])
        c12 = compose(p1, p2)
        @test [e.kind for e in history(c12)] == [:build, :bind_policy, :build, :compose]
        @test last(history(c12)).inputs == [:state, :signal]
        @test length(history(p1)) == 1 && length(history(p2)) == 2

        # 7. otimes (:otimes)
        q3 = rename_boxes(rename_wires(p3, :outcome => :outcome2, :report => :report2),
                          :reporting => :reporting2, :credit => :credit2)
        @test history(q3) == history(p3)
        t = otimes(p3, q3)
        @test [e.kind for e in history(t)] == [:build, :build, :otimes]
        @test last(history(t)).inputs == [:outcome, :outcome2]

        # Associativity and swapped == emulated: mathematical equality ignores history.
        left_c = compose(compose(p1, p2), p3)
        right_c = compose(p1, compose(p2, p3))
        @test history(left_c) != history(right_c)
        @test left_c == right_c

        emulated = with_error(decision_pipeline(belief_box(:prior, TH, x.prior),
                                                channel_box(:survey, TH, ZZ, L′),
                                                policy_box(:manager, ZZ, AA),
                                                consequence_box(:model, (AA, TH), YY,
                                                                x.consequence),
                                                utility_box(:animals, YY, x.u_outcome),
                                                utility_box(:handling, AA, x.u_action)),
                              :survey => ε)
        @test history(replaced) != history(emulated)
        @test replaced == emulated
    end

    @testset "pipeline_card" begin
        x = random_pieces(rng)
        p = with_error(bind_policy(closed_pipeline(x), :manager => [:none, :treat]),
                       :survey => 1 // 10)
        card = pipeline_card(p; title="Frog survey")
        @test occursin("# Pipeline card: Frog survey", card)
        @test occursin("## Interface", card)
        @test occursin("## Boxes", card)
        @test occursin("## Fidelity", card)
        @test occursin("## Provenance history", card)
        @test occursin("`survey`", card)
        @test occursin("`bind_policy`", card)
        @test occursin("`with_error`", card)
        @test occursin("0.1", card)

        id_card = pipeline_card(identity_pipeline(TH))
        @test occursin("*No boxes.*", id_card)
        @test occursin("*No recorded events.*", id_card)

        RC = CategoricalDecisionAnalysis.ResilienceCore
        ledger = RC.derivation_ledger(p; model_name=:frog_survey)
        @test ledger.model_name == :frog_survey
        @test length(ledger.events) == length(history(p))
        @test ledger.metadata[:fidelity_bound] ≈ Float64(fidelity_bound(p))
        @test occursin("frog_survey", RC.ledger_markdown(ledger))
    end
end
