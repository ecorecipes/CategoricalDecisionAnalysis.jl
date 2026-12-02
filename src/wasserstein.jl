# Wasserstein-1 (earth-mover / Kantorovich-Rubinstein) fidelity bounds (Phase D.2):
#
#   |E_p[u] - E_q[u]| <= L(u) * W_1(p, q)
#
# where L(u) = max_{i != j} |u_i - u_j| / d(i, j) is the Lipschitz constant of utility u
# on a finite metric space (X, d). Strictly tighter than the total-variation bound
# B * TV(p, q) (and decision-loss bound 2 * B * TV(p, q)) when probability mass shifts
# between adjacent size, age, or pathogen-load bins.

function _check_prob_vector(p::AbstractVector{<:Real}, name::AbstractString)
    isempty(p) && throw(ArgumentError("$name must be non-empty"))
    atol = _default_atol(eltype(p))
    all(x -> isfinite(x) && x >= -atol, p) ||
        throw(InvalidBeliefError("$name has a negative or non-finite entry"))
    abs(sum(p) - 1) <= atol ||
        throw(InvalidBeliefError("$name sums to $(sum(p)), not to one"))
    return p
end

function _check_1d_grid(x::AbstractVector{<:Real})
    isempty(x) && throw(ArgumentError("1D metric grid must be non-empty"))
    all(isfinite, x) || throw(ArgumentError("1D metric grid entries must be finite"))
    for i in 1:(length(x) - 1)
        x[i] < x[i + 1] ||
            throw(
            ArgumentError(
                "1D metric grid must be strictly increasing, got " *
                    "x[$i] = $(x[i]) >= x[$(i + 1)] = $(x[i + 1])"
            )
        )
    end
    return x
end

function _check_metric_matrix(D::AbstractMatrix{<:Real})
    n, m = size(D)
    n == m && n >= 1 ||
        throw(ArgumentError("metric matrix must be nonempty and square, got ($n, $m)"))
    all(isfinite, D) || throw(ArgumentError("metric matrix entries must be finite"))
    atol = _default_atol(eltype(D))
    for i in 1:n
        abs(D[i, i]) <= atol ||
            throw(ArgumentError("metric matrix diagonal D[$i, $i] = $(D[i, i]) != 0"))
        for j in (i + 1):n
            D[i, j] >= -atol && D[j, i] >= -atol ||
                throw(ArgumentError("metric matrix has negative entry D[$i, $j]"))
            abs(D[i, j] - D[j, i]) <= atol ||
                throw(
                ArgumentError(
                    "metric matrix is not symmetric at ($i, $j): " *
                        "$(D[i, j]) vs $(D[j, i])"
                )
            )
        end
    end
    for i in 1:n, j in 1:n, k in 1:n
        D[i, k] <= D[i, j] + D[j, k] + atol ||
            throw(
            ArgumentError(
                "metric matrix violates the triangle inequality at " *
                    "($i, $j, $k): $(D[i, k]) > $(D[i, j]) + $(D[j, k])"
            )
        )
    end
    return D
end

"""
    wasserstein_distance(p, q, metric::AbstractVector{<:Real})
    wasserstein_distance(p, q, metric::AbstractMatrix{<:Real}; optimizer=nothing)

Exact 1-Wasserstein (Kantorovich–Rubinstein / earth-mover) distance `W₁(p, q)` between two
finite probability distributions `p` and `q` (probability vectors or `FiniteBelief`s):

- When `metric` is a strictly increasing 1D coordinate vector `x` (for example ordered
  size, stage, or pathogen-load bin centres), computes the exact closed-form CDF integral
  `W₁(p, q) = Σ_{i=1}^{n-1} |F_p(i) − F_q(i)| (x_{i+1} − x_i)`, preserving exact `Rational`
  arithmetic.
- When `metric` is an `n × n` finite distance matrix `D` (validated for nonnegativity,
  zero diagonal, symmetry, and the triangle inequality), solves the exact optimal-transport
  linear programme via JuMP and `DecisionAnalysis.solve_program` (exact `Rational{BigInt}`
  simplex by default, or an optional `optimizer` such as `HiGHS.Optimizer`).
"""
function wasserstein_distance(
        p::AbstractVector{<:Real}, q::AbstractVector{<:Real},
        grid::AbstractVector{<:Real}; optimizer = nothing
    )
    _check_prob_vector(p, "p")
    _check_prob_vector(q, "q")
    _check_1d_grid(grid)
    n = length(grid)
    length(p) == n && length(q) == n ||
        throw(DimensionMismatch("lengths of p ($(length(p))), q ($(length(q))), and grid ($n) must match"))
    T = promote_type(eltype(p), eltype(q), eltype(grid))
    n == 1 && return zero(T)
    fp = zero(T)
    fq = zero(T)
    total = zero(T)
    @inbounds for i in 1:(n - 1)
        fp += p[i]
        fq += q[i]
        total += abs(fp - fq) * (grid[i + 1] - grid[i])
    end
    return total
end

function wasserstein_distance(
        p::AbstractVector{<:Real}, q::AbstractVector{<:Real},
        D::AbstractMatrix{<:Real}; optimizer = nothing
    )
    _check_prob_vector(p, "p")
    _check_prob_vector(q, "q")
    _check_metric_matrix(D)
    n = size(D, 1)
    length(p) == n && length(q) == n ||
        throw(DimensionMismatch("lengths of p ($(length(p))) and q ($(length(q))) must match $n × $n metric"))
    S = promote_type(eltype(p), eltype(q), eltype(D))
    n == 1 && return zero(S)
    T = _exact(S) ? Rational{BigInt} : Float64
    model = JuMP.GenericModel{T}()
    γ = JuMP.@variable(model, [1:n, 1:n], lower_bound = zero(T), base_name = "γ")
    row_con = JuMP.@constraint(model, [i = 1:n], sum(γ[i, j] for j in 1:n) == T(p[i]))
    col_con = JuMP.@constraint(model, [j = 1:n], sum(γ[i, j] for i in 1:n) == T(q[j]))
    JuMP.@objective(model, Min, sum(T(D[i, j]) * γ[i, j] for i in 1:n, j in 1:n))
    prog = DecisionProgram(:wasserstein_distance, model, (; γ), (; row_con, col_con))
    sol = solve_program(prog; optimizer)
    sol.status === :optimal || throw(LinearProgramError(:wasserstein_distance, sol.status))
    obj = sol.objective
    if _exact(S) && S <: Rational{Int} &&
            typemin(Int) <= numerator(obj) <= typemax(Int) &&
            typemin(Int) <= denominator(obj) <= typemax(Int)
        return Rational{Int}(obj)
    end
    return _exact(S) ? obj : Float64(obj)
end

function wasserstein_distance(p::FiniteBelief, q::FiniteBelief, metric; optimizer = nothing)
    p.states == q.states ||
        throw(LabelMismatchError("belief states", p.states, q.states))
    return wasserstein_distance(p.probabilities, q.probabilities, metric; optimizer)
end

"""
    lipschitz_constant(u::AbstractVector{<:Real}, metric) -> Real

The exact Lipschitz constant of utility vector `u` with respect to `metric` (either a
strictly increasing 1D coordinate vector `x` or an `n × n` finite distance matrix `D`):

    L(u) = max_{i ≠ j} |u_i − u_j| / d(i, j).

For a 1D ordered grid, the maximum is attained on adjacent pairs and computed in `O(n)`
exact arithmetic. Preserves exact `Rational` types when both `u` and `metric` are exact.
"""
function lipschitz_constant(u::AbstractVector{<:Real}, grid::AbstractVector{<:Real})
    _check_1d_grid(grid)
    n = length(grid)
    length(u) == n ||
        throw(DimensionMismatch("utility length $(length(u)) != grid length $n"))
    all(isfinite, u) || throw(ArgumentError("utility entries must be finite"))
    S = promote_type(eltype(u), eltype(grid))
    exact = _exact(S)
    T = exact ? (S <: Integer ? Rational{Int} : S) : Float64
    n <= 1 && return zero(T)
    best = zero(T)
    @inbounds for i in 1:(n - 1)
        du = abs(u[i + 1] - u[i])
        dx = grid[i + 1] - grid[i]
        slope = exact ? du // dx : Float64(du) / Float64(dx)
        slope > best && (best = slope)
    end
    return best
end

function lipschitz_constant(u::AbstractVector{<:Real}, D::AbstractMatrix{<:Real})
    _check_metric_matrix(D)
    n = size(D, 1)
    length(u) == n ||
        throw(DimensionMismatch("utility length $(length(u)) != metric size $n"))
    all(isfinite, u) || throw(ArgumentError("utility entries must be finite"))
    S = promote_type(eltype(u), eltype(D))
    exact = _exact(S)
    T = exact ? (S <: Integer ? Rational{Int} : S) : Float64
    n <= 1 && return zero(T)
    best = zero(T)
    @inbounds for i in 1:n, j in (i + 1):n
        du = abs(u[i] - u[j])
        dij = D[i, j]
        if iszero(dij)
            iszero(du) ||
                throw(
                ArgumentError(
                    "utility differs at zero-distance states ($i, $j): " *
                        "$(u[i]) != $(u[j])"
                )
            )
            continue
        end
        slope = exact ? du // dij : Float64(du) / Float64(dij)
        slope > best && (best = slope)
    end
    return best
end

"""
    wasserstein_fidelity_bound(p, q, u::AbstractVector{<:Real}, metric;
                               decision_loss=false, optimizer=nothing) -> Real
    wasserstein_fidelity_bound(bound::ResilienceCore.CoarseningBound,
                               u::AbstractVector{<:Real}, metric;
                               decision_loss=false) -> Real

Kantorovich–Rubinstein expectation fidelity bound `L(u) · W₁(p, q)` proving

    |E_p[u] − E_q[u]| ≤ L(u) · W₁(p, q),

where `L(u) =` [`lipschitz_constant`](@ref)`(u, metric)` and `W₁(p, q) =`
[`wasserstein_distance`](@ref)`(p, q, metric)`. Pass `decision_loss = true` for the
corresponding policy-selection decision-loss bound `2 · L(u) · W₁(p, q)`.

Also consumes a `ResilienceCore.CoarseningBound` whose `metric === :wasserstein`. Strictly
tighter than the total-variation bound `B · TV(p, q)` (and `2 · B · TV(p, q)`) whenever
approximation error shifts mass locally between adjacent ordered bins.
"""
function wasserstein_fidelity_bound(
        p, q, u::AbstractVector{<:Real}, metric;
        decision_loss::Bool = false, optimizer = nothing
    )
    w1 = wasserstein_distance(p, q, metric; optimizer)
    L = lipschitz_constant(u, metric)
    return decision_loss ? 2 * L * w1 : L * w1
end

function wasserstein_fidelity_bound(
        bound::ResilienceCore.CoarseningBound,
        u::AbstractVector{<:Real}, metric;
        decision_loss::Bool = false
    )
    bound.metric === :wasserstein ||
        throw(
        ArgumentError(
            "wasserstein_fidelity_bound requires a CoarseningBound with " *
                "metric === :wasserstein, got :$(bound.metric)"
        )
    )
    L = lipschitz_constant(u, metric)
    return decision_loss ? 2 * Float64(L) * bound.error_bound :
        Float64(L) * bound.error_bound
end
