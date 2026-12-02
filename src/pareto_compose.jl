# Multi-objective Pareto-front composition (theorem S3 of the Lean development,
# `Finite/ParetoComposition.lean`): scalar optimisation does not compose across open
# decision diagrams, but Pareto fronts over additive objectives and stochastic kernels DO
# compose, because pruning dominated vectors commutes with Minkowski addition, positive
# scaling, and nonnegative stochastic kernel pullbacks.

"""
    ParetoFrontValue(objectives, points, labels)

A finite non-dominated Pareto front over `length(objectives)` additive objectives (higher
is better in every coordinate): `points[i]` is a payoff vector of length
`length(objectives)` and `labels[i]` identifies a policy or choice attaining it.

Two `ParetoFrontValue`s are equal (`==`) when they share the same `objectives` and the
same set of non-dominated payoff vectors. Exact integer/rational entries stay exact.
"""
struct ParetoFrontValue{T <: Real, L}
    objectives::Vector{Symbol}
    points::Vector{Vector{T}}
    labels::Vector{L}
    function ParetoFrontValue(
            objectives::AbstractVector{Symbol},
            points::AbstractVector{<:AbstractVector{T}},
            labels::AbstractVector{L}
        ) where {T <: Real, L}
        k = length(objectives)
        k >= 1 || throw(ArgumentError("ParetoFrontValue requires at least one objective"))
        allunique(objectives) ||
            throw(ArgumentError("objective names must be distinct: $objectives"))
        length(points) == length(labels) ||
            throw(ArgumentError("$(length(points)) points for $(length(labels)) labels"))
        for pt in points
            length(pt) == k ||
                throw(ArgumentError("point of length $(length(pt)) for $k objectives"))
        end
        return new{T, L}(
            collect(Symbol, objectives), [collect(T, pt) for pt in points],
            collect(L, labels)
        )
    end
end

Base.length(f::ParetoFrontValue) = length(f.points)
Base.isempty(f::ParetoFrontValue) = isempty(f.points)

function Base.:(==)(a::ParetoFrontValue, b::ParetoFrontValue)
    return a.objectives == b.objectives && issetequal(a.points, b.points)
end

function Base.show(io::IO, f::ParetoFrontValue)
    return print(
        io, "ParetoFrontValue(", join(f.objectives, ", "), "; ", length(f),
        " point", length(f) == 1 ? "" : "s", ")"
    )
end

function _vec_dominates(u::AbstractVector, v::AbstractVector; atol::Real = 0, rtol::Real = 0)
    strict = false
    @inbounds for i in eachindex(u, v)
        tol = iszero(atol) && iszero(rtol) ? zero(u[i] - v[i]) :
            max(atol, rtol * max(abs(u[i]), abs(v[i])))
        u[i] + tol < v[i] && return false
        if u[i] > v[i] + tol
            strict = true
        end
    end
    return strict
end

function _vec_equal(u::AbstractVector, v::AbstractVector; atol::Real = 0, rtol::Real = 0)
    iszero(atol) && iszero(rtol) && return u == v
    @inbounds for i in eachindex(u, v)
        tol = max(atol, rtol * max(abs(u[i]), abs(v[i])))
        abs(u[i] - v[i]) <= tol || return false
    end
    return true
end

"""
    pareto_frontier(points; labels=nothing, objectives=nothing, atol=0, rtol=0) -> ParetoFrontValue
    pareto_frontier(front::ParetoFrontValue; atol=0, rtol=0) -> ParetoFrontValue

Keep the non-dominated vectors of `points` (higher is better in every objective),
deduplicating identical payoff vectors (retaining the first label). Matches Lean's
`paretoFilter` (`Finite/ParetoComposition.lean`): every point of the input is either on
the returned front or strictly dominated by a point on it (`exists_mem_paretoFilter_ge`),
and applying `pareto_frontier` twice is idempotent (`paretoFilter_idempotent`).
"""
function pareto_frontier(
        points::AbstractVector{<:AbstractVector{<:Real}}; labels = nothing,
        objectives = nothing, atol::Real = 0, rtol::Real = 0
    )
    isempty(points) &&
        throw(ArgumentError("pareto_frontier requires at least one payoff vector"))
    k = length(first(points))
    all(p -> length(p) == k, points) ||
        throw(ArgumentError("all payoff vectors must have the same length"))
    T = mapreduce(eltype, promote_type, points)
    vecs = [collect(T, p) for p in points]
    labs = labels === nothing ? collect(1:length(vecs)) : collect(labels)
    length(labs) == length(vecs) ||
        throw(ArgumentError("$(length(labs)) labels for $(length(vecs)) points"))
    objs = objectives === nothing ? [Symbol(:obj_, i) for i in 1:k] :
        Symbol[Symbol(o) for o in objectives]
    keep_pts = Vector{T}[]
    keep_labs = eltype(labs)[]
    for i in eachindex(vecs)
        vi = vecs[i]
        dominated = false
        for j in eachindex(vecs)
            i == j && continue
            if _vec_dominates(vecs[j], vi; atol, rtol)
                dominated = true
                break
            end
        end
        dominated && continue
        any(u -> _vec_equal(u, vi; atol, rtol), keep_pts) && continue
        push!(keep_pts, vi)
        push!(keep_labs, labs[i])
    end
    return ParetoFrontValue(objs, keep_pts, keep_labs)
end

function pareto_frontier(f::ParetoFrontValue; atol::Real = 0, rtol::Real = 0)
    return pareto_frontier(f.points; labels = f.labels, objectives = f.objectives, atol, rtol)
end

"""
    pareto_sum(F::ParetoFrontValue, G::ParetoFrontValue; atol=0, rtol=0) -> ParetoFrontValue

Pruned Minkowski sum of two Pareto fronts over the same objectives:
`pareto_frontier({u + v : u ∈ F, v ∈ G})`, pairing each composite point with the label
`(label_F, label_G)`. By Lean theorem S3 (`paretoFilter_minkowskiSum_eq`), pruning `F`
and `G` before adding yields the exact same global Pareto front as adding first and
pruning afterward.
"""
function pareto_sum(F::ParetoFrontValue, G::ParetoFrontValue; atol::Real = 0, rtol::Real = 0)
    F.objectives == G.objectives ||
        throw(
        ArgumentError(
            "pareto_sum requires matching objectives: $(F.objectives) " *
                "vs $(G.objectives)"
        )
    )
    T = promote_type(eltype(first(F.points)), eltype(first(G.points)))
    pts = Vector{T}[]
    labs = Tuple{eltype(F.labels), eltype(G.labels)}[]
    for (u, lf) in zip(F.points, F.labels), (v, lg) in zip(G.points, G.labels)
        push!(pts, T[u[i] + v[i] for i in eachindex(u)])
        push!(labs, (lf, lg))
    end
    return pareto_frontier(pts; labels = labs, objectives = F.objectives, atol, rtol)
end

function _pareto_scale(c::Real, F::ParetoFrontValue)
    T = promote_type(typeof(c), eltype(first(F.points)))
    pts = [T[c * u[i] for i in eachindex(u)] for u in F.points]
    return ParetoFrontValue(F.objectives, pts, F.labels)
end

"""
    pareto_pullback(K::AbstractMatrix, fronts::AbstractVector{<:ParetoFrontValue}; atol=0, rtol=0)
        -> Vector{ParetoFrontValue}
    pareto_pullback(K::FiniteKernel, fronts::AbstractVector{<:ParetoFrontValue}; atol=0, rtol=0)
        -> Vector{ParetoFrontValue}

Pull a vector of per-outcome Pareto fronts `fronts[y]` back through a column-stochastic
kernel `K[y, x] = P(y | x)`. For each input `x`, computes the nonnegative-weighted
Minkowski expectation `Σ_y K[y, x] · fronts[y]` with branch-by-branch Pareto pruning.

By Lean theorem S3 (`paretoFilter_weightedMinkowski_eq`), pruning each outcome's Pareto
front before pulling back through `K` yields the **exact same** Pareto front as
enumerating all outcome-contingent policies and pruning globally.
"""
function pareto_pullback(
        K::AbstractMatrix{<:Real},
        fronts::AbstractVector{<:ParetoFrontValue}; atol::Real = 0,
        rtol::Real = 0
    )
    ny, nx = size(K)
    length(fronts) == ny ||
        throw(ArgumentError("kernel has $ny outcomes for $(length(fronts)) fronts"))
    ny >= 1 || throw(ArgumentError("pareto_pullback requires at least one outcome"))
    defect = _stochastic_defect(K, "kernel")
    defect === nothing || throw(ArgumentError(defect))
    objs = first(fronts).objectives
    all(f -> f.objectives == objs, fronts) ||
        throw(ArgumentError("all outcome Pareto fronts must share the same objectives"))
    k = length(objs)
    return map(1:nx) do x
        acc = nothing
        for y in 1:ny
            w = K[y, x]
            iszero(w) && continue
            branch = _pareto_scale(w, fronts[y])
            branch_labeled = ParetoFrontValue(
                objs, branch.points,
                [
                    Pair{Int, Any}[y => l]
                        for l in branch.labels
                ]
            )
            if acc === nothing
                acc = pareto_frontier(branch_labeled; atol, rtol)
            else
                merged = pareto_sum(acc, branch_labeled; atol, rtol)
                flat_labs = [vcat(l1, l2) for (l1, l2) in merged.labels]
                acc = ParetoFrontValue(objs, merged.points, flat_labs)
            end
        end
        if acc === nothing
            T = promote_type(eltype(K), eltype(first(first(fronts).points)))
            return ParetoFrontValue(objs, [zeros(T, k)], [Pair{Int, Any}[]])
        end
        return acc
    end
end

function pareto_pullback(K::FiniteKernel, fronts::AbstractVector{<:ParetoFrontValue}; kw...)
    return pareto_pullback(kernel_matrix(K), fronts; kw...)
end

# Resolve objective specifications: either `nothing` (each utility box is one objective) or
# a collection of `obj_name => box_or_boxes` pairs.
function _resolve_objectives(p::DecisionPipeline, objectives)
    util_names = Symbol[s.name for s in _specs(p) if s.kind === :utility]
    if objectives === nothing
        isempty(util_names) &&
            throw(PipelineStructureError("the pipeline has no utility boxes"))
        return util_names, [Symbol[u] for u in util_names]
    end
    pairs_list = objectives isa NamedTuple ? collect(pairs(objectives)) :
        collect(objectives)
    isempty(pairs_list) &&
        throw(ArgumentError("objectives must name at least one objective"))
    names = Symbol[]
    groups = Vector{Symbol}[]
    util_set = Set(util_names)
    for item in pairs_list
        if item isa Pair
            oname = Symbol(first(item))
            raw = last(item)
            boxes = raw isa Union{Symbol, AbstractString} ? Symbol[Symbol(raw)] :
                Symbol[Symbol(b) for b in raw]
        else
            oname = Symbol(item)
            boxes = Symbol[oname]
        end
        for b in boxes
            b in util_set ||
                throw(
                PipelineStructureError(
                    "objective `$oname` names utility box " *
                        "`$b`, which is not a utility box of the " *
                        "pipeline ($util_names)"
                )
            )
        end
        push!(names, oname)
        push!(groups, boxes)
    end
    allunique(names) || throw(ArgumentError("objective names must be distinct: $names"))
    return names, groups
end

# Keep only the utility boxes in `keep_utils` (zero utility if empty).
function _restrict_utilities(p::DecisionPipeline, keep_utils::Vector{Symbol})
    keep_set = Set(keep_utils)
    specs = [s for s in _specs(p) if s.kind !== :utility || s.name in keep_set]
    return _assemble(_axes(p), specs, p.inputs, p.outputs; history = p.history)
end

# Enumerate all deterministic policies for the open policy boxes of `p`.
function _deterministic_policies(p::DecisionPipeline)
    open = _open_policies(p)
    isempty(open) && return [NamedTuple()]
    per_box = map(open) do s
        action_axis = _axis(p, _box_out(s))
        obs_axes = FiniteAxis[_axis(p, w) for w in s.ins]
        obs_shape = Tuple(length(a) for a in obs_axes)
        nobs = prod(obs_shape; init = 1)
        return map(Iterators.product(ntuple(_ -> action_axis.labels, nobs)...)) do choice
            arr = isempty(obs_shape) ? first(choice) :
                reshape(collect(Symbol, choice), obs_shape)
            return s.name => arr
        end
    end
    return vec(
        map(Iterators.product(per_box...)) do tup
            return NamedTuple{Tuple(first.(tup))}(Tuple(last.(tup)))
        end
    )
end

# Expected objective vector per input state for a bound pipeline `q`.
function _bound_objective_vectors(q::DecisionPipeline, obj_groups::Vector{Vector{Symbol}})
    nin = isempty(q.inputs) ? 1 : length(joint_states(dom(q)))
    nout = isempty(q.outputs) ? 1 : length(joint_states(codom(q)))
    per_obj = map(obj_groups) do boxes
        if isempty(boxes)
            return zeros(Int, nin)
        end
        vk = evaluate(_restrict_utilities(q, boxes))
        W = reshape(vk.reward, nout, nin)
        return vec(sum(W; dims = 1))
    end
    T = mapreduce(eltype, promote_type, per_obj)
    return [T[per_obj[j][x] for j in eachindex(per_obj)] for x in 1:nin]
end

"""
    open_pareto_front(p::DecisionPipeline; objectives=nothing, atol=0, rtol=0) -> NamedTuple

Compute the exact multi-objective Pareto front of an open or closed
[`DecisionPipeline`](@ref) for each input state of `dom(p)`.

Each `:utility` box of `p` defines one objective when `objectives === nothing`;
otherwise `objectives` maps objective names to utility box names (or tuples of box names
whose utilities add, e.g. `[:frogs => (:frogs_1, :frogs_2), :effort => (:effort_1,
:effort_2)]`). Returns `(; inputs, objectives, fronts)` where `fronts[i]` is the
[`ParetoFrontValue`](@ref) at `inputs[i]`, labelled by the attaining deterministic
policies of `p`'s open policy boxes. Exact in, exact out on rationals.
"""
function open_pareto_front(
        p::DecisionPipeline; objectives = nothing, atol::Real = 0,
        rtol::Real = 0
    )
    obj_names, obj_groups = _resolve_objectives(p, objectives)
    inputs = isempty(p.inputs) ? [()] : joint_states(dom(p))
    nin = length(inputs)
    policies = _deterministic_policies(p)
    by_input = [Vector{Any}[] for _ in 1:nin]
    for pol in policies
        q = isempty(pol) ? p : bind_policy(p, pairs(pol)...)
        vecs = _bound_objective_vectors(q, obj_groups)
        for x in 1:nin
            push!(by_input[x], vecs[x])
        end
    end
    fronts = map(1:nin) do x
        T = mapreduce(v -> mapreduce(typeof, promote_type, v), promote_type, by_input[x])
        pts = Vector{T}[T[T(c) for c in v] for v in by_input[x]]
        return pareto_frontier(pts; labels = policies, objectives = obj_names, atol, rtol)
    end
    return (; inputs, objectives = obj_names, fronts)
end

"""
    pareto_compose(p1::DecisionPipeline, p2::DecisionPipeline; objectives=nothing,
                   atol=0, rtol=0) -> NamedTuple

Sequential multi-objective Pareto-front composition of two open pipelines
`p1 : X → Y` and `p2 : Y → Z` (theorem S3, Lean `paretoFilter_minkowskiSum_eq` and
`paretoFilter_weightedMinkowski_eq`).

Instead of enumerating every global joint policy of `compose(p1, p2)`, computes the
local Pareto front of `p2` at each interface state `y ∈ Y`, pulls it back through each
local policy of `p1` via [`pareto_pullback`](@ref), adds `p1`'s stage-1 objective
vectors via [`pareto_sum`](@ref), and prunes at every step.

Requires every open policy box of `p2` to observe `dom(p2)` (so branch-wise Pareto
policies on `Y` are realisable in `compose(p1, p2)`). `objectives` maps objective names
to utility box names spanning `p1` and `p2` (for example
`[:frogs => (:frogs_1, :frogs_2), :effort => (:effort_1, :effort_2)]`), or defaults to
pairing the utility boxes of `p1` and `p2` in order when they have the same count.
Returns `(; inputs, objectives, fronts)` matching `open_pareto_front(compose(p1, p2);
objectives)` identically.
"""
function pareto_compose(
        p1::DecisionPipeline, p2::DecisionPipeline; objectives = nothing,
        atol::Real = 0, rtol::Real = 0
    )
    codom(p1) == dom(p2) || throw(
        WireMismatchError(
            :pareto_compose, nothing, codom(p1),
            dom(p2)
        )
    )
    _check_disjoint(:pareto_compose, p1, p2, p1.outputs)
    for s in _open_policies(p2)
        issubset(p2.inputs, s.ins) ||
            throw(
            PipelineStructureError(
                "`pareto_compose`: open policy box `$(s.name)` " *
                    "in the second pipeline does not observe all " *
                    "interface wires $(p2.inputs) (it observes " *
                    "$(s.ins)), so local Pareto fronts cannot be " *
                    "chosen conditionally on the interface"
            )
        )
    end
    u1 = Symbol[s.name for s in _specs(p1) if s.kind === :utility]
    u2 = Symbol[s.name for s in _specs(p2) if s.kind === :utility]
    u1_set, u2_set = Set(u1), Set(u2)
    obj_names = Symbol[]
    g1 = Vector{Symbol}[]
    g2 = Vector{Symbol}[]
    if objectives === nothing
        (length(u1) == length(u2) && !isempty(u1)) ||
            throw(
            PipelineStructureError(
                "`pareto_compose`: give `objectives` explicitly " *
                    "when the two pipelines do not have the same " *
                    "nonempty number of utility boxes " *
                    "($(length(u1)) vs $(length(u2)))"
            )
        )
        obj_names = copy(u1)
        g1 = [Symbol[b] for b in u1]
        g2 = [Symbol[b] for b in u2]
    else
        pairs_list = objectives isa NamedTuple ? collect(pairs(objectives)) :
            collect(objectives)
        isempty(pairs_list) &&
            throw(ArgumentError("objectives must name at least one objective"))
        for item in pairs_list
            item isa Pair ||
                throw(
                ArgumentError(
                    "each objective in `pareto_compose` must be " *
                        "`name => boxes`, got $item"
                )
            )
            oname = Symbol(first(item))
            raw = last(item)
            boxes = raw isa Union{Symbol, AbstractString} ? Symbol[Symbol(raw)] :
                Symbol[Symbol(b) for b in raw]
            b1 = Symbol[]
            b2 = Symbol[]
            for b in boxes
                if b in u1_set
                    push!(b1, b)
                elseif b in u2_set
                    push!(b2, b)
                else
                    throw(
                        PipelineStructureError(
                            "objective `$oname` names utility box " *
                                "`$b`, which is in neither pipeline"
                        )
                    )
                end
            end
            push!(obj_names, oname)
            push!(g1, b1)
            push!(g2, b2)
        end
        allunique(obj_names) ||
            throw(ArgumentError("objective names must be distinct: $obj_names"))
    end
    # Local Pareto fronts of p2 for each interface state y ∈ Y.
    f2 = open_pareto_front(
        p2; objectives = [n => bs for (n, bs) in zip(obj_names, g2)],
        atol, rtol
    )
    inputs = isempty(p1.inputs) ? [()] : joint_states(dom(p1))
    nin = length(inputs)
    pols1 = _deterministic_policies(p1)
    by_input_pts = [Vector{Any}[] for _ in 1:nin]
    by_input_labs = [Any[] for _ in 1:nin]
    for pol1 in pols1
        q1 = isempty(pol1) ? p1 : bind_policy(p1, pairs(pol1)...)
        K1 = kernel_matrix(evaluate(q1).kernel)
        r1 = _bound_objective_vectors(q1, g1)
        pulled = pareto_pullback(K1, f2.fronts; atol, rtol)
        for x in 1:nin
            stage1 = ParetoFrontValue(obj_names, [r1[x]], [pol1])
            combined = pareto_sum(stage1, pulled[x]; atol, rtol)
            append!(by_input_pts[x], combined.points)
            append!(by_input_labs[x], combined.labels)
        end
    end
    fronts = map(1:nin) do x
        T = mapreduce(
            v -> mapreduce(typeof, promote_type, v), promote_type,
            by_input_pts[x]
        )
        pts = Vector{T}[T[T(c) for c in v] for v in by_input_pts[x]]
        return pareto_frontier(
            pts; labels = by_input_labs[x], objectives = obj_names, atol,
            rtol
        )
    end
    return (; inputs, objectives = obj_names, fronts)
end
