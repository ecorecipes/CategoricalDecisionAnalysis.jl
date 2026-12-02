# First-class morphisms between DecisionPipelines (Phase D.2): natural ACSet
# transformations on `SchDecisionPipeline` with fidelity/error monotonicity verification.

"""
    PipelineMorphism(source::DecisionPipeline, target::DecisionPipeline, acset_map::ACSetTransformation)

A first-class morphism `source → target` between two [`DecisionPipeline`](@ref)s, wrapping a
natural `ACSetTransformation` on `SchDecisionPipeline` (`Wire`, `Box`, `InPort`, `OutPort`
and attributes `Name`, `Labels`).

Construction validates that `acset_map` maps `source.graph` into `target.graph` and satisfies
`Catlab.CategoricalAlgebra.is_natural(acset_map)`. Build morphisms with
[`pipeline_morphism`](@ref) or [`id_pipeline_morphism`](@ref), compose them with
[`compose_morphisms`](@ref) (or `compose`), and check fidelity/error monotonicity with
[`preserves_fidelity`](@ref).
"""
struct PipelineMorphism{M <: ACSetTransformation}
    source::DecisionPipeline
    target::DecisionPipeline
    acset_map::M
    function PipelineMorphism(
            source::DecisionPipeline, target::DecisionPipeline,
            acset_map::M
        ) where {M <: ACSetTransformation}
        dom(acset_map) == source.graph ||
            throw(
            PipelineStructureError(
                "`PipelineMorphism`: acset_map domain does not " *
                    "match source pipeline graph"
            )
        )
        codom(acset_map) == target.graph ||
            throw(
            PipelineStructureError(
                "`PipelineMorphism`: acset_map codomain does not " *
                    "match target pipeline graph"
            )
        )
        is_natural(acset_map) ||
            throw(
            PipelineStructureError(
                "`PipelineMorphism`: acset_map is not a natural " *
                    "transformation of SchDecisionPipeline"
            )
        )
        return new{M}(source, target, acset_map)
    end
end

dom(m::PipelineMorphism) = m.source
codom(m::PipelineMorphism) = m.target

function Base.:(==)(a::PipelineMorphism, b::PipelineMorphism)
    return a.source == b.source && a.target == b.target &&
        a.acset_map[:Wire] == b.acset_map[:Wire] &&
        a.acset_map[:Box] == b.acset_map[:Box] &&
        a.acset_map[:InPort] == b.acset_map[:InPort] &&
        a.acset_map[:OutPort] == b.acset_map[:OutPort]
end

function Base.show(io::IO, m::PipelineMorphism)
    return print(
        io, "PipelineMorphism(", nparts(m.source.graph, :Box), " boxes → ",
        nparts(m.target.graph, :Box), " boxes, ", nparts(m.source.graph, :Wire),
        " wires → ", nparts(m.target.graph, :Wire), " wires)"
    )
end

function _normalize_name_map(mapping)
    mapping === nothing && return Dict{Symbol, Symbol}()
    mapping isa AbstractDict &&
        return Dict{Symbol, Symbol}(Symbol(k) => Symbol(v) for (k, v) in pairs(mapping))
    mapping isa NamedTuple &&
        return Dict{Symbol, Symbol}(Symbol(k) => Symbol(v) for (k, v) in pairs(mapping))
    return Dict{Symbol, Symbol}(Symbol(first(p)) => Symbol(last(p)) for p in mapping)
end

function _resolve_part_map(
        src_names::AbstractVector{Symbol},
        tgt_names::AbstractVector{Symbol},
        mapping, kind::AbstractString
    )
    if mapping isa AbstractVector{<:Integer}
        length(mapping) == length(src_names) ||
            throw(
            PipelineStructureError(
                "`$kind` index map has length $(length(mapping)) " *
                    "for $(length(src_names)) source parts"
            )
        )
        n_tgt = length(tgt_names)
        all(i -> 1 <= i <= n_tgt, mapping) ||
            throw(PipelineStructureError("`$kind` index map contains out-of-range index"))
        return Int[Int(i) for i in mapping]
    end
    dict = _normalize_name_map(mapping)
    tgt_idx = Dict(n => i for (i, n) in enumerate(tgt_names))
    return map(src_names) do sname
        tname = get(dict, sname, sname)
        idx = get(tgt_idx, tname, 0)
        idx == 0 &&
            throw(
            PipelineStructureError(
                "`pipeline_morphism`: source $kind `$sname` maps " *
                    "to `$tname`, which is not in the target pipeline"
            )
        )
        return idx
    end
end

function _build_attr_function(
        pairs_list::Vector{Pair{T, T}}, ::Type{T},
        what::AbstractString
    ) where {T}
    dict = Dict{T, T}()
    needs_map = false
    for (k, v) in pairs_list
        if haskey(dict, k) && dict[k] != v
            throw(
                PipelineStructureError(
                    "`pipeline_morphism`: inconsistent $what attribute " *
                        "mapping for `$k`: `$(dict[k])` vs `$v`"
                )
            )
        end
        dict[k] = v
        k != v && (needs_map = true)
    end
    needs_map || return nothing
    return SetFunction(x -> get(dict, x, x), SetOb(T), SetOb(T))
end

"""
    pipeline_morphism(source::DecisionPipeline, target::DecisionPipeline;
                      box_map=nothing, wire_map=nothing) -> PipelineMorphism
    pipeline_morphism(source::DecisionPipeline, target::DecisionPipeline,
                      acset_map::ACSetTransformation) -> PipelineMorphism

Construct a validated [`PipelineMorphism`](@ref) from `source` to `target`.

When `box_map` and `wire_map` are omitted, builds the canonical label-preserving embedding
matching boxes and wires by name. Otherwise `box_map` and `wire_map` may be dictionaries,
named tuples, vectors of `:src => :tgt` pairs, or integer part-index vectors; `InPort` and
`OutPort` mappings are inferred uniquely from box–wire incidence, attribute maps on `Name`
and `Labels` are attached automatically when boxes or wires are renamed or coarsened, and
`is_natural` on `SchDecisionPipeline` is verified.
"""
function pipeline_morphism(
        source::DecisionPipeline, target::DecisionPipeline,
        acset_map::ACSetTransformation
    )
    return PipelineMorphism(source, target, acset_map)
end

function pipeline_morphism(
        source::DecisionPipeline, target::DecisionPipeline;
        box_map = nothing, wire_map = nothing
    )
    gs, gt = source.graph, target.graph
    src_wires = Symbol[subpart(gs, w, :wire_name) for w in parts(gs, :Wire)]
    tgt_wires = Symbol[subpart(gt, w, :wire_name) for w in parts(gt, :Wire)]
    src_boxes = Symbol[subpart(gs, b, :box_name) for b in parts(gs, :Box)]
    tgt_boxes = Symbol[subpart(gt, b, :box_name) for b in parts(gt, :Box)]

    wmap = _resolve_part_map(src_wires, tgt_wires, wire_map, "wire")
    bmap = _resolve_part_map(src_boxes, tgt_boxes, box_map, "box")

    # Map InPort and OutPort by matching (box, wire) incidence in target.graph.
    tgt_in = Dict{Tuple{Int, Int}, Vector{Int}}()
    for p in parts(gt, :InPort)
        key = (subpart(gt, p, :in_box), subpart(gt, p, :in_wire))
        push!(get!(tgt_in, key, Int[]), p)
    end
    in_used = Dict{Tuple{Int, Int}, Int}()
    inmap = Int[]
    for p in parts(gs, :InPort)
        tb = bmap[subpart(gs, p, :in_box)]
        tw = wmap[subpart(gs, p, :in_wire)]
        cands = get(tgt_in, (tb, tw), Int[])
        isempty(cands) &&
            throw(
            PipelineStructureError(
                "`pipeline_morphism`: target box " *
                    "`$(tgt_boxes[tb])` has no input port on wire " *
                    "`$(tgt_wires[tw])`"
            )
        )
        k = get(in_used, (tb, tw), 0) + 1
        in_used[(tb, tw)] = k
        push!(inmap, cands[min(k, length(cands))])
    end

    tgt_out = Dict{Tuple{Int, Int}, Vector{Int}}()
    for p in parts(gt, :OutPort)
        key = (subpart(gt, p, :out_box), subpart(gt, p, :out_wire))
        push!(get!(tgt_out, key, Int[]), p)
    end
    out_used = Dict{Tuple{Int, Int}, Int}()
    outmap = Int[]
    for p in parts(gs, :OutPort)
        tb = bmap[subpart(gs, p, :out_box)]
        tw = wmap[subpart(gs, p, :out_wire)]
        cands = get(tgt_out, (tb, tw), Int[])
        isempty(cands) &&
            throw(
            PipelineStructureError(
                "`pipeline_morphism`: target box " *
                    "`$(tgt_boxes[tb])` has no output port on wire " *
                    "`$(tgt_wires[tw])`"
            )
        )
        k = get(out_used, (tb, tw), 0) + 1
        out_used[(tb, tw)] = k
        push!(outmap, cands[min(k, length(cands))])
    end

    # Attribute maps (nothing -> identity when attributes already agree strictly).
    name_pairs = Pair{Symbol, Symbol}[]
    for w in parts(gs, :Wire)
        push!(
            name_pairs,
            subpart(gs, w, :wire_name) => subpart(gt, wmap[w], :wire_name)
        )
    end
    for b in parts(gs, :Box)
        push!(
            name_pairs,
            subpart(gs, b, :box_name) => subpart(gt, bmap[b], :box_name)
        )
        push!(
            name_pairs,
            subpart(gs, b, :box_kind) => subpart(gt, bmap[b], :box_kind)
        )
    end
    label_pairs = Pair{Vector{Symbol}, Vector{Symbol}}[
        subpart(gs, w, :wire_labels) => subpart(
            gt,
            wmap[w],
            :wire_labels
        )
            for w in parts(gs, :Wire)
    ]

    name_fn = _build_attr_function(name_pairs, Symbol, "Name")
    label_fn = _build_attr_function(label_pairs, Vector{Symbol}, "Labels")

    comps = if name_fn === nothing && label_fn === nothing
        (Wire = wmap, Box = bmap, InPort = inmap, OutPort = outmap)
    else
        (
            Wire = wmap, Box = bmap, InPort = inmap, OutPort = outmap,
            Name = name_fn === nothing ? SetFunction(SetOb(Symbol)) : name_fn,
            Labels = label_fn === nothing ? SetFunction(SetOb(Vector{Symbol})) : label_fn,
        )
    end
    f = ACSetTransformation(comps, gs, gt)
    return PipelineMorphism(source, target, f)
end

"""
    id_pipeline_morphism(p::DecisionPipeline) -> PipelineMorphism

The identity [`PipelineMorphism`](@ref) on `p`: every wire, box, and port maps to itself.
"""
function id_pipeline_morphism(p::DecisionPipeline)
    g = p.graph
    f = ACSetTransformation(
        (
            Wire = collect(parts(g, :Wire)),
            Box = collect(parts(g, :Box)),
            InPort = collect(parts(g, :InPort)),
            OutPort = collect(parts(g, :OutPort)),
        ), g, g
    )
    return PipelineMorphism(p, p, f)
end

function _apply_attr_comp(comp, x)
    return comp === nothing ? x : comp(x)
end

"""
    compose_morphisms(f::PipelineMorphism, g::PipelineMorphism) -> PipelineMorphism
    compose_morphisms(f::PipelineMorphism, g::PipelineMorphism, h::PipelineMorphism, rest...)

Sequential composition `f ; g : A → C` of composable [`PipelineMorphism`](@ref)s
`f : A → B` and `g : B → C` (also available via Catlab's `compose(f, g)`). Preserves
naturality on `SchDecisionPipeline` for both strict embeddings and attribute-renaming /
coarse-graining morphisms.
"""
function compose_morphisms(f::PipelineMorphism, g::PipelineMorphism)
    f.target == g.source && codom(f.acset_map) == dom(g.acset_map) ||
        throw(
        PipelineStructureError(
            "`compose_morphisms`: target of first morphism does " *
                "not match source of second morphism"
        )
    )
    fa, ga = f.acset_map, g.acset_map
    gs, gt = f.source.graph, g.target.graph
    wmap = Int[ga[:Wire](fa[:Wire](i)) for i in parts(gs, :Wire)]
    bmap = Int[ga[:Box](fa[:Box](i)) for i in parts(gs, :Box)]
    inmap = Int[ga[:InPort](fa[:InPort](i)) for i in parts(gs, :InPort)]
    outmap = Int[ga[:OutPort](fa[:OutPort](i)) for i in parts(gs, :OutPort)]

    fN, gN = fa[:Name], ga[:Name]
    fL, gL = fa[:Labels], ga[:Labels]
    comps = if fN === nothing && gN === nothing && fL === nothing && gL === nothing
        (Wire = wmap, Box = bmap, InPort = inmap, OutPort = outmap)
    else
        compN = SetFunction(
            x -> _apply_attr_comp(gN, _apply_attr_comp(fN, x)),
            SetOb(Symbol), SetOb(Symbol)
        )
        compL = SetFunction(
            x -> _apply_attr_comp(gL, _apply_attr_comp(fL, x)),
            SetOb(Vector{Symbol}), SetOb(Vector{Symbol})
        )
        (Wire = wmap, Box = bmap, InPort = inmap, OutPort = outmap, Name = compN, Labels = compL)
    end
    h = ACSetTransformation(comps, gs, gt)
    return PipelineMorphism(f.source, g.target, h)
end

function compose_morphisms(
        f::PipelineMorphism, g::PipelineMorphism,
        h::PipelineMorphism, rest::PipelineMorphism...
    )
    return compose_morphisms(compose_morphisms(f, g), h, rest...)
end

compose(f::PipelineMorphism, g::PipelineMorphism) = compose_morphisms(f, g)
function compose(
        f::PipelineMorphism, g::PipelineMorphism, h::PipelineMorphism,
        rest::PipelineMorphism...
    )
    return compose_morphisms(f, g, h, rest...)
end

"""
    preserves_fidelity(m::PipelineMorphism; atol=0) -> Bool

Check whether the [`PipelineMorphism`](@ref) `m : source → target` respects compositional
fidelity and error monotonicity:

1. For every target box `b′`, the sum of stated errors over all source boxes in its fiber
   `m⁻¹(b′)` does not exceed the stated error of `b′` (for embeddings, `ε(b) ≤ ε(m(b))`;
   for coarse-grainings merging boxes `b₁, …, bₖ ↦ b′`, `Σ ε(bᵢ) ≤ ε(b′)`).
2. Diagram-level error and decision-loss bounds are non-decreasing:
   `total_error(source) ≤ total_error(target)` and
   `fidelity_bound(source) ≤ fidelity_bound(target)` (up to `atol`).

Reflexive on [`id_pipeline_morphism`](@ref) and closed under [`compose_morphisms`](@ref).
"""
function preserves_fidelity(m::PipelineMorphism; atol::Real = 0)
    gs, gt = m.source.graph, m.target.graph
    fiber_errors = Dict{Int, Float64}()
    for b in parts(gs, :Box)
        sname = subpart(gs, b, :box_name)
        tb = m.acset_map[:Box](b)
        fiber_errors[tb] = get(fiber_errors, tb, 0.0) +
            Float64(get(m.source.errors, sname, 0))
    end
    for (tb, src_sum) in fiber_errors
        tname = subpart(gt, tb, :box_name)
        tgt_err = Float64(get(m.target.errors, tname, 0))
        src_sum <= tgt_err + atol || return false
    end
    Float64(total_error(m.source)) <= Float64(total_error(m.target)) + atol || return false
    Float64(fidelity_bound(m.source)) <= Float64(fidelity_bound(m.target)) + atol ||
        return false
    return true
end
