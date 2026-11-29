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

# Phase D Bridges 4 & 5: Ecological observation and rollout pipeline builders
# ---------------------------------------------------------------------------

"""
    observation_pipeline(prior::AbstractBelief, channel::FiniteKernel,
                         payoff::PayoffTable; observe=true,
                         name=:observation_pipeline) -> DecisionPipeline
    observation_pipeline(prior::AbstractVector{<:Real}, channel::FiniteKernel,
                         payoff::PayoffTable; kwargs...) -> DecisionPipeline

Compile any typed `FiniteKernels.FiniteKernel` observation channel (for example from
`Chytridiomycosis` occupancy/HMM/multistate models or `CategoricalCellularAutomata` spatial
sensors) together with `prior` and `payoff` into a [`DecisionPipeline`](@ref) ready for
`evsi`, [`value_of_information`](@ref), [`observation_can_matter`](@ref),
[`export_policy_certificate`](@ref), and [`export_deficiency_lower_bound_witness`](@ref).

When `observe = true` (the default), the policy box `:decide` reads the channel's output
wire so `evsi(p)` and `observation_experiment(p)` extract the exact channel; pass
`observe = false` to leave the policy blind to the channel wire (for example to query
`observation_can_matter(p, signal_wire)`). Preserves exact `Rational` entries.
"""
function observation_pipeline(prior::AbstractBelief, channel::FiniteKernel,
                              payoff::PayoffTable; observe::Bool=true,
                              name::Symbol=:observation_pipeline)
    dom_axes = factors(channel.dom)
    codom_axes = factors(channel.codom)
    isempty(dom_axes) &&
        throw(ArgumentError("`observation_pipeline` requires a conditional channel with " *
                            "non-empty domain (state space)"))
    isempty(codom_axes) &&
        throw(ArgumentError("`observation_pipeline` requires a channel with non-empty " *
                            "codomain (observation space)"))
    st_labels = length(dom_axes) == 1 ? copy(dom_axes[1].labels) : _joint_labels(dom_axes)
    st_labels == payoff.states ||
        throw(WireMismatchError(:observation_pipeline, :state, payoff.states, st_labels))
    st_name = length(dom_axes) == 1 ? dom_axes[1].name : :state
    st_wire = FiniteAxis(st_name, st_labels)

    sig_labels = length(codom_axes) == 1 ? copy(codom_axes[1].labels) :
                 _joint_labels(codom_axes)
    raw_sig_name = length(codom_axes) == 1 ? codom_axes[1].name : :signal
    sig_name = raw_sig_name === st_name ? Symbol(raw_sig_name, :_obs) : raw_sig_name
    sig_wire = FiniteAxis(sig_name, sig_labels)

    act_name = (:action === st_name || :action === sig_name) ? :decision_action : :action
    act_wire = FiniteAxis(act_name, copy(payoff.actions))

    parts = DecisionPipeline[belief_box(:prior, st_wire, prior),
                             channel_box(:observe, st_wire, sig_wire,
                                         kernel_matrix(channel)),
                             policy_box(:decide, observe ? sig_wire : (), act_wire),
                             utility_box(:payoff, (act_wire, st_wire), payoff.Q)]
    box_names = Symbol[s.name for part in parts for s in _specs(part)]
    ev = PipelineEvent(:build, name, box_names)
    return _glue(parts, nothing, Symbol[]; history=PipelineEvent[ev])
end

function observation_pipeline(prior::AbstractVector{<:Real}, channel::FiniteKernel,
                              payoff::PayoffTable; kwargs...)
    return observation_pipeline(FiniteBelief(payoff.states, prior), channel, payoff;
                                kwargs...)
end

function _rollout_transition_3d(tr, states::Vector{Symbol}, actions::Vector{Symbol})
    nS = length(states)
    nA = length(actions)
    if tr === nothing
        T = zeros(Int, nS, nA, nS)
        for a in 1:nA, s in 1:nS
            T[s, a, s] = 1
        end
        return T
    end
    if tr isa AbstractArray{<:Real,3}
        size(tr) == (nS, nA, nS) ||
            throw(ArgumentError("3D transition array has size $(size(tr)); expected ($nS, $nA, $nS)"))
        return tr
    end
    if tr isa Union{FiniteKernel,ResilienceCore.MarkovKernel,AbstractMatrix{<:Real}}
        M = _as_transition_matrix(tr, states)
        size(M) == (nS, nS) ||
            throw(ArgumentError("transition matrix has size $(size(M)); expected ($nS, $nS)"))
        T = Array{eltype(M),3}(undef, nS, nA, nS)
        for a in 1:nA
            T[:, a, :] .= M
        end
        return T
    end
    pairs_list = tr isa NamedTuple ? collect(pairs(tr)) :
                 tr isa AbstractDict ? collect(pairs(tr)) : collect(tr)
    by_act = Dict(Symbol(first(kv)) => _as_transition_matrix(last(kv), states)
                  for kv in pairs_list)
    mats = map(actions) do a
        haskey(by_act, a) ||
            throw(ArgumentError("transitions missing action `:$a` (have $(collect(keys(by_act))))"))
        M = by_act[a]
        size(M) == (nS, nS) ||
            throw(ArgumentError("transition matrix for `:$a` has size $(size(M)); expected ($nS, $nS)"))
        return M
    end
    E = mapreduce(eltype, promote_type, mats)
    T = Array{E,3}(undef, nS, nA, nS)
    for (ai, M) in enumerate(mats)
        T[:, ai, :] .= M
    end
    return T
end

function _rollout_payoff_objectives(payoff, horizon::Integer)
    if payoff isa PayoffTable
        return [(:util, fill(payoff, horizon))]
    elseif payoff isa AbstractVector{<:PayoffTable}
        length(payoff) == horizon ||
            throw(ArgumentError("expected $horizon stage PayoffTables, got $(length(payoff))"))
        return [(:util, collect(payoff))]
    end
    pairs_list = payoff isa NamedTuple ? collect(pairs(payoff)) :
                 payoff isa AbstractDict ? collect(pairs(payoff)) : collect(payoff)
    isempty(pairs_list) &&
        throw(ArgumentError("payoff must specify at least one objective"))
    return map(pairs_list) do kv
        oname = Symbol(first(kv))
        val = last(kv)
        tbls = if val isa PayoffTable
            fill(val, horizon)
        elseif val isa AbstractVector{<:PayoffTable}
            length(val) == horizon ||
                throw(ArgumentError("objective `:$oname` has $(length(val)) tables for horizon $horizon"))
            collect(val)
        else
            throw(ArgumentError("objective `:$oname` must map to a PayoffTable or vector of PayoffTables"))
        end
        return (oname, tbls)
    end
end

function _obs_channel_table(obs, states::Vector{Symbol})
    if obs isa Experiment
        obs.states === nothing || obs.states == states ||
            throw(WireMismatchError(:rollout_decision_pipeline, :state, states, obs.states))
        return obs.likelihood, copy(obs.signals)
    elseif obs isa FiniteKernel
        dom_axes = factors(obs.dom)
        codom_axes = factors(obs.codom)
        st_labels = length(dom_axes) == 1 ? dom_axes[1].labels : _joint_labels(dom_axes)
        st_labels == states ||
            throw(WireMismatchError(:rollout_decision_pipeline, :state, states, st_labels))
        sigs = length(codom_axes) == 1 ? copy(codom_axes[1].labels) :
               _joint_labels(codom_axes)
        return kernel_matrix(obs), sigs
    end
    throw(ArgumentError("observation must be `nothing`, an `Experiment`, or a `FiniteKernel`, " *
                        "got $(typeof(obs))"))
end

"""
    rollout_decision_pipeline(prior, transitions, payoff; horizon=2,
                              observations=nothing, discount=1, start_stage=1,
                              outputs=Symbol[], name=:rollout_pipeline) -> DecisionPipeline

Compile a finite-horizon dynamical rollout over `horizon` stages into a multi-stage
[`DecisionPipeline`](@ref) supporting [`evaluate`](@ref), [`fidelity_bound`](@ref),
[`dag_fidelity_bound`](@ref), [`pareto_compose`](@ref), [`strategy_program`](@ref), and
value-of-information analysis.

- `prior`: initial belief over `:state_<start_stage>` (`AbstractBelief`, probability vector,
  or `nothing` to leave `:state_<start_stage>` as an open input wire for sequential
  composition and [`pareto_compose`](@ref)).
- `transitions`: stationary or time-varying transition operator(s) (`FiniteKernel`,
  `ResilienceCore.MarkovKernel`, column-stochastic matrix, action-keyed mapping, 3D array
  `(n_states, n_actions, n_states)`, or `nothing` for static state).
- `payoff`: a `PayoffTable`, a length-`horizon` vector of `PayoffTable`s, or a mapping
  `obj_name => PayoffTable` for multi-objective rollouts.
- `observations`: `nothing`, an `Experiment` or `FiniteKernel`, or a length-`horizon`
  schedule of observation channels. When omitted, `:act_<t>` observes `:state_<t>` at
  stages `t > start_stage` (and at `start_stage` when `prior === nothing`) for Markov
  feedback policies, and `()` at `start_stage` when `prior !== nothing`.
"""
function rollout_decision_pipeline(prior, transitions, payoff; horizon::Integer=2,
                                   observations=nothing, discount::Real=1,
                                   start_stage::Integer=1, outputs=Symbol[],
                                   name::Symbol=:rollout_pipeline)
    horizon >= 1 || throw(ArgumentError("horizon must be at least 1, got $horizon"))
    start_stage >= 1 ||
        throw(ArgumentError("start_stage must be at least 1, got $start_stage"))
    H = Int(horizon)
    t0 = Int(start_stage)
    out_syms = Symbol[Symbol(o) for o in outputs]

    objs = _rollout_payoff_objectives(payoff, H)
    ref_tbl = first(objs)[2][1]
    states = copy(ref_tbl.states)
    actions = copy(ref_tbl.actions)
    for (oname, tbls) in objs, tbl in tbls
        (tbl.states == states && tbl.actions == actions) ||
            throw(ArgumentError("all payoff tables in `rollout_decision_pipeline` must " *
                                "share the same actions and states (mismatch in `:$oname`)"))
    end

    expose_next = Symbol(:state_, t0 + H) in out_syms
    n_trans = expose_next ? H : H - 1
    trans_sched = if n_trans == 0
        Any[]
    elseif transitions isa AbstractVector && !isempty(transitions) &&
           !(first(transitions) isa Pair)
        length(transitions) == n_trans ||
            throw(ArgumentError("time-varying transitions has length $(length(transitions)); " *
                                "expected $n_trans"))
        [_rollout_transition_3d(tr, states, actions) for tr in transitions]
    else
        T3 = _rollout_transition_3d(transitions, states, actions)
        [T3 for _ in 1:n_trans]
    end

    obs_sched = if observations === nothing
        fill(nothing, H)
    elseif observations isa AbstractVector && !isempty(observations)
        length(observations) == H ||
            throw(ArgumentError("time-varying observations has length $(length(observations)); " *
                                "expected $H"))
        collect(observations)
    else
        fill(observations, H)
    end

    parts = DecisionPipeline[]
    st_w(s) = FiniteAxis(Symbol(:state_, s), states)
    act_w(s) = FiniteAxis(Symbol(:act_, s), actions)

    if prior !== nothing
        pb = prior isa AbstractBelief ? prior : FiniteBelief(states, prior)
        push!(parts, belief_box(:prior, st_w(t0), pb))
    end

    for k in 1:H
        s = t0 + k - 1
        sw = st_w(s)
        aw = act_w(s)
        pol_ins = if obs_sched[k] !== nothing
            L_k, sigs_k = _obs_channel_table(obs_sched[k], states)
            ow = FiniteAxis(Symbol(:obs_, s), sigs_k)
            push!(parts, channel_box(Symbol(:obs_, s), sw, ow, L_k))
            ow
        else
            (k == 1 && prior !== nothing) ? () : sw
        end
        push!(parts, policy_box(Symbol(:act_, s), pol_ins, aw))
        disc = k == 1 ? 1 : discount^(k - 1)
        for (oname, tbls) in objs
            Q_k = k == 1 ? tbls[k].Q : disc .* tbls[k].Q
            push!(parts, utility_box(Symbol(oname, :_, s), (aw, sw), Q_k))
        end
        if k <= n_trans
            push!(parts,
                  consequence_box(Symbol(:trans_, s), (aw, sw), st_w(s + 1),
                                  trans_sched[k]))
        end
    end

    box_names = Symbol[s.name for part in parts for s in _specs(part)]
    ev = PipelineEvent(:build, name, box_names)
    return _glue(parts, nothing, out_syms; history=PipelineEvent[ev])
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

function _adaptive_period_experiments(problem::DecisionProblem, ex, actions::Vector{Symbol})
    ex === nothing && return Union{Nothing,Experiment}[nothing for _ in actions]
    ex isa Experiment && return Union{Nothing,Experiment}[ex for _ in actions]
    pairs_list = ex isa NamedTuple ? collect(pairs(ex)) :
                 ex isa AbstractDict ? collect(pairs(ex)) : collect(ex)
    named = Dict(Symbol(first(p)) => last(p) for p in pairs_list)
    return Union{Nothing,Experiment}[get(named, a, nothing) for a in actions]
end

function _adaptive_obs_table(exps::Vector{Union{Nothing,Experiment}}, nS::Int)
    nA = length(exps)
    sigs = Symbol[]
    has_none = false
    T = Int
    for e in exps
        if e === nothing
            has_none = true
        else
            T = promote_type(T, eltype(e.likelihood))
            for s in e.signals
                s in sigs || push!(sigs, s)
            end
        end
    end
    no_sig = :no_signal
    if has_none
        while no_sig in sigs
            no_sig = Symbol(no_sig, :_)
        end
        push!(sigs, no_sig)
    end
    isempty(sigs) && push!(sigs, :no_signal)
    nZ = length(sigs)
    sig_idx = Dict(s => i for (i, s) in enumerate(sigs))
    O = zeros(T, nZ, nA, nS)
    for (ai, e) in enumerate(exps)
        if e === nothing
            O[sig_idx[no_sig], ai, :] .= one(T)
        else
            for (r, s) in enumerate(e.signals)
                O[sig_idx[s], ai, :] .= e.likelihood[r, :]
            end
        end
    end
    return sigs, O
end

function _build_adaptive_pipeline(problem::DecisionProblem, experiments, mat_transitions,
                                  horizon::Integer, discount::Real, signal_of::Symbol,
                                  payoffs)
    H = Int(horizon)
    states = copy(problem.payoff.states)
    actions = feasible_actions(problem)
    nS = length(states)
    belief = problem.belief isa SampleBelief ?
             FiniteBelief(states, probabilities(problem.belief)) : problem.belief

    Qs = if payoffs === nothing
        [problem.payoff.Q[problem.feasible, :] for _ in 1:H]
    else
        [tbl.Q[problem.feasible, :] for tbl in payoffs]
    end

    is_exp_sched = experiments isa AbstractVector && !isempty(experiments) &&
                   !(first(experiments) isa Pair)
    exp_sched = [is_exp_sched ?
                 _adaptive_period_experiments(problem, experiments[t], actions) :
                 _adaptive_period_experiments(problem, experiments, actions)
                 for t in 1:H]

    is_tr_sched = mat_transitions isa AbstractVector && !isempty(mat_transitions) &&
                  !(first(mat_transitions) isa Pair)
    trans_sched = [is_tr_sched ?
                   _rollout_transition_3d(mat_transitions[t], states, actions) :
                   _rollout_transition_3d(mat_transitions, states, actions)
                   for t in 1:max(H - 1, 0)]

    st_w(t) = FiniteAxis(Symbol(:state_, t), states)
    act_w(t) = FiniteAxis(Symbol(:act_, t), actions)

    parts = DecisionPipeline[belief_box(:state_1, st_w(1), belief)]
    obs_wires = FiniteAxis[]
    for t in 1:H
        sw = st_w(t)
        aw = act_w(t)
        pol_ins = isempty(obs_wires) ? () : Tuple(obs_wires)
        push!(parts, policy_box(Symbol(:act_, t), pol_ins, aw))
        Q_t = t == 1 ? Qs[t] : (discount^(t - 1)) .* Qs[t]
        push!(parts, utility_box(Symbol(:util_, t), (aw, sw), Q_t))
        if t < H
            push!(parts,
                  consequence_box(Symbol(:transition_, t), (aw, sw), st_w(t + 1),
                                  trans_sched[t]))
        end
        sigs_t, O_t = _adaptive_obs_table(exp_sched[t], nS)
        ow = FiniteAxis(Symbol(:obs_, t), sigs_t)
        obs_state = (signal_of === :next && t < H) ? st_w(t + 1) : sw
        push!(parts, channel_box(Symbol(:obs_, t), (aw, obs_state), ow, O_t))
        push!(obs_wires, ow)
    end
    return decision_pipeline(parts...)
end

"""
    adaptive_pipeline(problem::DecisionProblem, experiments; horizon=2, discount=1,
                      transitions=nothing, signal_of=:current, payoffs=nothing, kw...)
        -> NamedTuple

Categorical bridge for `DecisionAnalysis.adaptive_management`: accepts transition
operators as `FiniteKernel`s, `ResilienceCore.MarkovKernel`s, or column-stochastic
matrices (stationary or time-varying), lifts every experiment and transition into typed
`FiniteKernel`s via [`finite_kernel`](@ref), unrolls the full `horizon`-stage adaptive
management problem into a genuine multi-stage [`DecisionPipeline`](@ref) ACSet (`pipeline`)
with explicit per-stage `:state_t`, `:obs_t`, `:act_t`, `:transition_t`, and `:util_t`
boxes and wires (`4 * horizon` boxes), and delegates the Bellman / belief-state
optimisation to `adaptive_management`.

Returns `(; result, problem, pipeline, experiment_kernels, transition_kernels, horizon,
discount, signal_of)`, where `result` is the exact `adaptive_management` output
(`no_learning ≤ passive ≤ active ≤ perfect`) and `pipeline` is the unrolled `DecisionPipeline`.
"""
function adaptive_pipeline(problem::DecisionProblem, experiments; horizon::Integer=2,
                           discount::Real=1, transitions=nothing,
                           signal_of::Symbol=:current, payoffs=nothing, kw...)
    states = problem.payoff.states
    mat_transitions = _convert_transitions(transitions, states)
    result = adaptive_management(problem, experiments; horizon, discount,
                                 transitions=mat_transitions, signal_of, payoffs, kw...)
    pipeline = _build_adaptive_pipeline(problem, experiments, mat_transitions, horizon,
                                        discount, signal_of, payoffs)
    experiment_kernels = _build_experiment_kernels(experiments)
    transition_kernels = _build_transition_kernels(mat_transitions, states)
    return (; result, problem, pipeline, experiment_kernels, transition_kernels, horizon,
            discount, signal_of)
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
