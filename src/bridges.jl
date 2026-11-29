# Kernel bridges (component 9 of the plan): model-side stochastic operators as
# FiniteKernels, so that model components can be boxes of a pipeline. Anything that
# needs a model package belongs in an extension of that package, not here.

"""
    finite_kernel(P::AbstractMatrix, input, output=input; orientation=:columns, atol) -> FiniteKernel
    finite_kernel(m::ResilienceCore.MarkovKernel, input, output; atol) -> FiniteKernel

A stochastic matrix as a `FiniteKernel` from the wire `input` to the wire `output`
(each written `:name => labels`, or a `FiniteAxis`).

- With `orientation = :columns` (the default) the matrix is column-stochastic,
  `P[y, x] = P(y | x)`: the convention of FiniteKernels and of the likelihood of an
  `Experiment`.
- With `orientation = :rows` it is row-stochastic, `P[x, y] = P(y | x)`: the
  convention of most Markov-chain and hidden-Markov-model code, and of
  `ResilienceCore.MarkovKernel`, whose method uses it.

The element type is kept, so a rational matrix gives an exact kernel. A matrix that
is not stochastic in the stated orientation throws FiniteKernels'
`KernelNormalizationError`. The table of the kernel (`kernel.table`) is what
[`channel_box`](@ref) and [`consequence_box`](@ref) take.

A transition matrix maps a variable to itself at the next step, and the wires of a
pipeline are named, so the two ends need different names (`:state_t`,
`:state_next`) even when their labels are the same.
"""
function finite_kernel(P::AbstractMatrix{<:Real}, input, output=input;
                       orientation::Symbol=:columns,
                       atol::Real=_exact(eltype(P)) ? 0 : FiniteKernels.DEFAULT_ATOL)
    orientation in (:columns, :rows) ||
        throw(ArgumentError("`orientation` must be :columns or :rows, got :$orientation"))
    X, Y = FiniteSpace(_axis_of(input)), FiniteSpace(_axis_of(output))
    K = orientation === :columns ? P : permutedims(P)
    return FiniteKernel(X, Y, K; atol)
end

function finite_kernel(m::ResilienceCore.MarkovKernel, input, output; atol::Real=1e-8)
    return finite_kernel(m.P, input, output; orientation=:rows, atol)
end

function finite_kernel(b::FiniteBelief; name::Symbol=:state,
                       atol::Real=_default_atol(eltype(b.probabilities)))
    return FiniteKernel(b; name, atol)
end

function finite_kernel(e::Experiment; state_name::Symbol=:state,
                       signal_name::Symbol=:signal,
                       atol::Real=_default_atol(eltype(e.likelihood)))
    return FiniteKernel(e; state_name, signal_name, atol)
end

# Track-3/4 categorical bridges: adaptive management, value of waiting, scenario design
# -------------------------------------------------------------------------------------

function _as_transition_matrix(T::FiniteKernel, states)
    return kernel_matrix(T)
end
function _as_transition_matrix(T::ResilienceCore.MarkovKernel, states)
    return permutedims(T.P)
end
_as_transition_matrix(T::AbstractMatrix{<:Real}, states) = T

function _convert_transitions(transitions, states)
    transitions === nothing && return nothing
    if transitions isa
       Union{FiniteKernel,ResilienceCore.MarkovKernel,AbstractMatrix{<:Real}}
        return _as_transition_matrix(transitions, states)
    end
    if transitions isa AbstractVector && !isempty(transitions) &&
       !(first(transitions) isa Pair)
        return [_convert_transitions(t, states) for t in transitions]
    end
    pairs_list = transitions isa NamedTuple ? collect(pairs(transitions)) :
                 transitions isa AbstractDict ? collect(pairs(transitions)) :
                 collect(transitions)
    return [Symbol(first(p)) => _as_transition_matrix(last(p), states) for p in pairs_list]
end

function _build_transition_kernels(mat_transitions, states)
    mat_transitions === nothing && return nothing
    in_wire = :state => states
    out_wire = :state_next => states
    if mat_transitions isa AbstractMatrix
        return finite_kernel(mat_transitions, in_wire, out_wire)
    end
    if mat_transitions isa AbstractVector && !isempty(mat_transitions) &&
       !(first(mat_transitions) isa Pair)
        return [_build_transition_kernels(t, states) for t in mat_transitions]
    end
    return [first(p) => finite_kernel(last(p), in_wire, out_wire) for p in mat_transitions]
end

function _build_experiment_kernels(experiments)
    experiments === nothing && return nothing
    experiments isa Experiment && return finite_kernel(experiments)
    if experiments isa AbstractVector && !isempty(experiments) &&
       !(first(experiments) isa Pair)
        return [_build_experiment_kernels(e) for e in experiments]
    end
    pairs_list = experiments isa NamedTuple ? collect(pairs(experiments)) :
                 experiments isa AbstractDict ? collect(pairs(experiments)) :
                 collect(experiments)
    return [Symbol(first(p)) => (last(p) === nothing ? nothing : finite_kernel(last(p)))
            for p in pairs_list]
end

"""
    adaptive_pipeline(problem::DecisionProblem, experiments; horizon=2, discount=1,
                      transitions=nothing, signal_of=:current, payoffs=nothing, kw...)
        -> NamedTuple

Categorical bridge for `DecisionAnalysis.adaptive_management`: accepts transition
operators as `FiniteKernel`s, `ResilienceCore.MarkovKernel`s, or column-stochastic
matrices (stationary or time-varying), lifts every experiment and transition into typed
`FiniteKernel`s via [`finite_kernel`](@ref), and delegates the Bellman / belief-state
optimisation to `adaptive_management`.

Returns `(; result, problem, experiment_kernels, transition_kernels, horizon, discount,
signal_of)`, where `result` is the exact `adaptive_management` output (`no_learning ≤
passive ≤ active ≤ perfect`).
"""
function adaptive_pipeline(problem::DecisionProblem, experiments; horizon::Integer=2,
                           discount::Real=1, transitions=nothing,
                           signal_of::Symbol=:current, payoffs=nothing, kw...)
    states = problem.payoff.states
    mat_transitions = _convert_transitions(transitions, states)
    result = adaptive_management(problem, experiments; horizon, discount,
                                 transitions=mat_transitions, signal_of, payoffs, kw...)
    experiment_kernels = _build_experiment_kernels(experiments)
    transition_kernels = _build_transition_kernels(mat_transitions, states)
    return (; result, problem, experiment_kernels, transition_kernels, horizon, discount,
            signal_of)
end

"""
    waiting_pipeline(problem::DecisionProblem, delayed::PayoffTable,
                     experiment::Experiment) -> NamedTuple

Categorical two-branch pipeline representation of `DecisionAnalysis.value_of_waiting`:
constructs `now_pipeline` (act now without observation) and `wait_pipeline` (observe
`experiment` through a [`channel_box`](@ref), then act on the `delayed` payoffs), and
reads off the value of waiting and its decomposition
`value = evsi_delayed − delay_cost`, matching `value_of_waiting` identically on exact
and floating-point problems.

Returns `(; value, wait, act_now_value, waiting_value, delay_cost, evsi_delayed,
evsi_now, now_pipeline, wait_pipeline, policy)`.
"""
function waiting_pipeline(problem::DecisionProblem, delayed::PayoffTable,
                          experiment::Experiment)
    w = value_of_waiting(problem, delayed, experiment)
    actions = feasible_actions(problem)
    states = problem.payoff.states
    signals = experiment.signals
    Q_now = problem.payoff.Q[problem.feasible, :]
    Q_late = delayed.Q[problem.feasible, :]
    belief = problem.belief isa SampleBelief ?
             FiniteBelief(states, probabilities(problem.belief)) : problem.belief
    st_wire = :state => states
    act_wire = :action => actions
    sig_wire = :signal => signals
    now_pipeline = decision_pipeline(belief_box(:prior, st_wire, belief),
                                     policy_box(:decide_now, (), act_wire),
                                     utility_box(:payoff_now, (act_wire, st_wire), Q_now))
    wait_pipeline = decision_pipeline(belief_box(:prior, st_wire, belief),
                                      channel_box(:observe, st_wire, sig_wire,
                                                  experiment.likelihood),
                                      policy_box(:decide_late, sig_wire, act_wire),
                                      utility_box(:payoff_late, (act_wire, st_wire),
                                                  Q_late))
    v_now = act_now_value(now_pipeline)
    voi_late = value_of_information(wait_pipeline)
    return (; value=voi_late.informed - v_now, wait=w.wait, act_now_value=v_now,
            waiting_value=voi_late.informed, delay_cost=v_now - voi_late.act_now,
            evsi_delayed=voi_late.evsi, evsi_now=w.evsi_now, now_pipeline, wait_pipeline,
            policy=w.policy)
end

"""
    scenario_pipeline(design::ScenarioDesign, table::OutcomeTable, utility;
                      baseline=nothing) -> NamedTuple

Lift a `ScenarioDesign` and its `OutcomeTable` runs under `utility` into a typed
[`DecisionPipeline`](@ref): the belief box holds `design_belief(design)` — a
`ScenarioSet` in the [`PowersetMonad`](@ref) when any uncertainty axis lacks weights, or
a `FiniteBelief` in the [`DistributionMonad`](@ref) when all uncertainty axes are
weighted — and `decision_problem(result.pipeline)` reproduces
`DecisionProblem(design, table, utility; baseline)` identically.

Returns `(; pipeline, problem, monad, design_class, purpose)`.
"""
function scenario_pipeline(design::ScenarioDesign, table::OutcomeTable, utility;
                           baseline=nothing)
    prob = DecisionProblem(design, table, utility; baseline)
    st_wire = :scenario => prob.payoff.states
    act_wire = :intervention => prob.payoff.actions
    p = decision_pipeline(belief_box(:scenarios, st_wire, prob.belief),
                          policy_box(:decision, (), act_wire),
                          utility_box(:outcome, (act_wire, st_wire), prob.payoff.Q))
    return (; pipeline=p, problem=prob, monad=belief_monad(prob.belief),
            design_class=design_class(design), purpose=design.purpose)
end

# Unified ResilienceCore provenance ledger bridge (Phase B.2).
function ResilienceCore.derivation_events(p::DecisionPipeline)
    return ResilienceCore.DerivationEvent[ResilienceCore.DerivationEvent(e.kind, e.target;
                                                                         inputs=e.inputs,
                                                                         verification=:checked_runtime,
                                                                         error_bound=e.error_bound,
                                                                         note=e.note,
                                                                         time=e.time)
                                          for e in history(p)]
end

function ResilienceCore.derivation_ledger(p::DecisionPipeline;
                                          model_name::Symbol=:decision_pipeline)
    meta = Dict{Symbol,Any}(:inputs => copy(p.inputs), :outputs => copy(p.outputs),
                            :nboxes => length(pipeline_boxes(p)),
                            :total_error => Float64(total_error(p)),
                            :fidelity_bound => Float64(fidelity_bound(p)))
    return ResilienceCore.ModelLedger(model_name, ResilienceCore.derivation_events(p), meta)
end
