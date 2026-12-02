# Graded credal kernels (Phase D.2; Liell-Cock & Staton 2025):
#
# Standard finitely generated credal sets (CredalMonad) are non-commutative and admit no
# monoidal tensor on their Kleisli category. Grading each credal kernel by its independence /
# epistemic-coupling discipline (`:independent`, `:strongly_independent`, `:epistemic_coupled`)
# restores a clean associative monoidal tensor (`tensor_graded`) over extreme generator pairs
# while tracking epistemic parameter coupling explicitly.

"""
    CREDAL_GRADES

The valid independence / coupling grades for [`GradedCredalKernel`](@ref):
`(:independent, :strongly_independent, :epistemic_coupled)`.
"""
const CREDAL_GRADES = (:independent, :strongly_independent, :epistemic_coupled)

"""
    GradedCredalKernel{T<:Real}(generators::Vector{FiniteKernel{T}}, grade::Symbol)
    GradedCredalKernel(generators::AbstractVector{<:FiniteKernel}, grade=:strongly_independent)

A finitely generated imprecise stochastic kernel `X → Y` annotated with an independence /
coupling `grade ∈ CREDAL_GRADES`:

- `:independent`: extreme generators combine independently across parallel tensor products
  (Cartesian product of extreme kernels).
- `:strongly_independent`: strong independence (convex hull of all pairwise Kronecker
  products of extreme generators, matching Levi / Cozman strong-independence credal sets).
- `:epistemic_coupled`: generators are indexed by a shared latent epistemic scenario, so
  parallel and sequential compositions pair matching generator indices `i` rather than
  forming all cross-products (yielding tighter lower/upper expectation bounds).

All generators must share the same `dom` and `codom`. Exact `Rational` element types are
preserved. See [`tensor_graded`](@ref), [`compose_graded`](@ref),
[`graded_lower_expectation`](@ref), and [`graded_upper_expectation`](@ref).
"""
struct GradedCredalKernel{T <: Real}
    generators::Vector{FiniteKernel{T}}
    grade::Symbol
    function GradedCredalKernel{T}(
            generators::AbstractVector{<:FiniteKernel},
            grade::Symbol
        ) where {T <: Real}
        isempty(generators) &&
            throw(ArgumentError("GradedCredalKernel requires at least one generating FiniteKernel"))
        grade in CREDAL_GRADES ||
            throw(ArgumentError("grade must be one of $CREDAL_GRADES, got :$grade"))
        d = first(generators).dom
        c = first(generators).codom
        for k in generators
            (k.dom == d && k.codom == c) ||
                throw(
                ArgumentError(
                    "all generators of a GradedCredalKernel must share " *
                        "the same domain and codomain"
                )
            )
        end
        gens = FiniteKernel{T}[
            FiniteKernel{T}(k.dom, k.codom, k.table; check = false)
                for k in generators
        ]
        # Preserve index ordering for :epistemic_coupled (duplicates may carry scenario pairing),
        # deduplicate for independent / strongly_independent hulls.
        stored = grade === :epistemic_coupled ? gens : unique(gens)
        return new{T}(stored, grade)
    end
end

function GradedCredalKernel(
        generators::AbstractVector{<:FiniteKernel},
        grade::Symbol = :strongly_independent
    )
    isempty(generators) &&
        throw(ArgumentError("GradedCredalKernel requires at least one generating FiniteKernel"))
    T = mapreduce(eltype, promote_type, generators)
    return GradedCredalKernel{T}(generators, grade)
end

dom(k::GradedCredalKernel) = first(k.generators).dom
codom(k::GradedCredalKernel) = first(k.generators).codom
Base.eltype(::Type{GradedCredalKernel{T}}) where {T} = T
Base.eltype(::GradedCredalKernel{T}) where {T} = T

function Base.:(==)(a::GradedCredalKernel, b::GradedCredalKernel)
    a.grade === b.grade && dom(a) == dom(b) && codom(a) == codom(b) || return false
    return a.grade === :epistemic_coupled ? a.generators == b.generators :
        issetequal(a.generators, b.generators)
end

function Base.hash(k::GradedCredalKernel, h::UInt)
    g = k.grade === :epistemic_coupled ? k.generators : Set(k.generators)
    return hash(g, hash(k.grade, hash(:GradedCredalKernel, h)))
end

function Base.show(io::IO, k::GradedCredalKernel{T}) where {T}
    return print(
        io, "GradedCredalKernel{", T, "}(", axis_names(dom(k)), " → ",
        axis_names(codom(k)), "; ", length(k.generators), " generator",
        length(k.generators) == 1 ? "" : "s", ", grade=:", k.grade, ")"
    )
end

function _join_credal_grades(g1::Symbol, g2::Symbol, op::AbstractString)
    if g1 === :epistemic_coupled || g2 === :epistemic_coupled
        g1 === g2 ||
            throw(
            ArgumentError(
                "`$op`: cannot combine :$g1 with :$g2; match grades or " *
                    "promote to :strongly_independent"
            )
        )
        return :epistemic_coupled
    end
    return (g1 === :independent && g2 === :independent) ? :independent :
        :strongly_independent
end

"""
    tensor_graded(k1::GradedCredalKernel, k2::GradedCredalKernel, ks...) -> GradedCredalKernel

Associative monoidal tensor product `k1 ⊗ k2` of [`GradedCredalKernel`](@ref)s (also
available via Catlab's `otimes`):

- For `:independent` and `:strongly_independent` grades, forms the Kronecker/tensor product
  `FiniteKernels.tensor_kernel(g1, g2)` over all pairs `(g1, g2)` of extreme generators.
- For `:epistemic_coupled` kernels with the same number of indexed generators, pairs
  matching indices `tensor_kernel(k1.generators[i], k2.generators[i])`.

Strictly associative: `tensor_graded(tensor_graded(k1, k2), k3) == tensor_graded(k1,
tensor_graded(k2, k3))`.
"""
function tensor_graded(k1::GradedCredalKernel, k2::GradedCredalKernel)
    grade = _join_credal_grades(k1.grade, k2.grade, "tensor_graded")
    T = promote_type(eltype(k1), eltype(k2))
    gens = if grade === :epistemic_coupled
        length(k1.generators) == length(k2.generators) ||
            throw(
            ArgumentError(
                "`tensor_graded`: :epistemic_coupled kernels must have " *
                    "the same number of generators ($(length(k1.generators)) " *
                    "vs $(length(k2.generators)))"
            )
        )
        FiniteKernel{T}[
            tensor_kernel(g1, g2)
                for (g1, g2) in zip(k1.generators, k2.generators)
        ]
    else
        FiniteKernel{T}[
            tensor_kernel(g1, g2)
                for g1 in k1.generators for g2 in k2.generators
        ]
    end
    return GradedCredalKernel{T}(gens, grade)
end

function tensor_graded(
        k1::GradedCredalKernel, k2::GradedCredalKernel,
        k3::GradedCredalKernel, ks::GradedCredalKernel...
    )
    return tensor_graded(tensor_graded(k1, k2), k3, ks...)
end

otimes(k1::GradedCredalKernel, k2::GradedCredalKernel) = tensor_graded(k1, k2)
function otimes(
        k1::GradedCredalKernel, k2::GradedCredalKernel, k3::GradedCredalKernel,
        ks::GradedCredalKernel...
    )
    return tensor_graded(k1, k2, k3, ks...)
end

"""
    compose_graded(k1::GradedCredalKernel, k2::GradedCredalKernel, ks...) -> GradedCredalKernel

Sequential composition `k1 ; k2` of composable [`GradedCredalKernel`](@ref)s (also
available via Catlab's `compose`): composes all generator pairs via
`FiniteKernels.compose_kernel` for `:independent` / `:strongly_independent` grades, or
paired matching generator indices for `:epistemic_coupled`.
"""
function compose_graded(k1::GradedCredalKernel, k2::GradedCredalKernel)
    grade = _join_credal_grades(k1.grade, k2.grade, "compose_graded")
    T = promote_type(eltype(k1), eltype(k2))
    gens = if grade === :epistemic_coupled
        length(k1.generators) == length(k2.generators) ||
            throw(
            ArgumentError(
                "`compose_graded`: :epistemic_coupled kernels must have " *
                    "the same number of generators ($(length(k1.generators)) " *
                    "vs $(length(k2.generators)))"
            )
        )
        FiniteKernel{T}[
            compose_kernel(g1, g2)
                for (g1, g2) in zip(k1.generators, k2.generators)
        ]
    else
        FiniteKernel{T}[
            compose_kernel(g1, g2)
                for g1 in k1.generators for g2 in k2.generators
        ]
    end
    return GradedCredalKernel{T}(gens, grade)
end

function compose_graded(
        k1::GradedCredalKernel, k2::GradedCredalKernel,
        k3::GradedCredalKernel, ks::GradedCredalKernel...
    )
    return compose_graded(compose_graded(k1, k2), k3, ks...)
end

compose(k1::GradedCredalKernel, k2::GradedCredalKernel) = compose_graded(k1, k2)
function compose(
        k1::GradedCredalKernel, k2::GradedCredalKernel, k3::GradedCredalKernel,
        ks::GradedCredalKernel...
    )
    return compose_graded(k1, k2, k3, ks...)
end

function _graded_expectations(k::GradedCredalKernel, u::AbstractArray{<:Real})
    ny = length(joint_states(codom(k)))
    uvec = vec(u)
    length(uvec) == ny ||
        throw(DimensionMismatch("utility has $(length(uvec)) entries for codomain of size $ny"))
    all(isfinite, uvec) || throw(ArgumentError("utility entries must be finite"))
    vals = [vec(transpose(kernel_matrix(g)) * uvec) for g in k.generators]
    return vals, isempty(dom(k))
end

"""
    graded_lower_expectation(k::GradedCredalKernel, u::AbstractArray{<:Real})

Evaluate the lower expectation `E̲[u | x] = min_{g ∈ gen(k)} Σ_y g(y | x) u(y)` of utility
`u` over the codomain of `k`. Returns a scalar when `k` is a state (`dom(k)` is empty), and
a vector indexed by `joint_states(dom(k))` for a conditional credal kernel.
"""
function graded_lower_expectation(k::GradedCredalKernel, u::AbstractArray{<:Real})
    vals, is_state = _graded_expectations(k, u)
    is_state && return minimum(only(v) for v in vals)
    nx = length(first(vals))
    return [minimum(v[x] for v in vals) for x in 1:nx]
end

"""
    graded_upper_expectation(k::GradedCredalKernel, u::AbstractArray{<:Real})

Evaluate the upper expectation `Ē[u | x] = max_{g ∈ gen(k)} Σ_y g(y | x) u(y)` of utility
`u` over the codomain of `k`. Satisfies conjugacy `E̲[-u] == -Ē[u]`.
"""
function graded_upper_expectation(k::GradedCredalKernel, u::AbstractArray{<:Real})
    vals, is_state = _graded_expectations(k, u)
    is_state && return maximum(only(v) for v in vals)
    nx = length(first(vals))
    return [maximum(v[x] for v in vals) for x in 1:nx]
end
