module CategoricalDecisionAnalysisBNLearningExt

using CategoricalDecisionAnalysis
using CategoricalDecisionAnalysis: FiniteAxis, FiniteSpace, FiniteKernel,
                                   GradedCredalKernel, PayoffTable, DecisionPipeline,
                                   with_error, observation_pipeline
using FiniteKernels: cpt
import ResilienceCore as RC
import BayesianNetworkLearning as BNL

function CategoricalDecisionAnalysis.finite_kernel(dcpt::BNL.DiscreteCPT;
                                                   exact::Bool=false)
    return BNL.cpt_to_finite_kernel(dcpt; exact=exact)
end

function CategoricalDecisionAnalysis.GradedCredalKernel(ccpt::BNL.CredalCPT;
                                                        grade::Symbol=:strongly_independent,
                                                        exact::Bool=false)
    parent_axes = [FiniteAxis(p, copy(st))
                   for (p, st) in zip(ccpt.parents, ccpt.parent_states)]
    child_axis = FiniteAxis(ccpt.node, copy(ccpt.states))
    p_dims = Tuple(length(st) for st in ccpt.parent_states)
    k_states = length(ccpt.states)

    if isempty(p_dims)
        pts = BNL.credal_extreme_points(ccpt, (); exact=exact)
        T = exact ? Rational{Int} : Float64
        gens = [FiniteKernel(FiniteSpace(), FiniteSpace(child_axis), T.(pt);
                             atol=exact ? 0 : 1e-10) for pt in pts]
        return GradedCredalKernel(gens, grade)
    end

    # Enumerate extreme distributions for each parent configuration and take their Cartesian product
    configs = [Tuple(ccpt.parent_states[d][ci[d]] for d in eachindex(ccpt.parents))
               for ci in CartesianIndices(p_dims)]
    per_cfg_pts = [BNL.credal_extreme_points(ccpt, cfg; exact=exact) for cfg in configs]
    T = exact && all(eltype(first(pts)) <: Rational for pts in per_cfg_pts) ?
        Rational{Int} : Float64
    gens = FiniteKernel{T}[]
    for choice in Iterators.product(per_cfg_pts...)
        tbl = Array{T}(undef, p_dims..., k_states)
        for (lin, ci) in enumerate(CartesianIndices(p_dims))
            vec = choice[lin]
            for c in 1:k_states
                tbl[ci, c] = T(vec[c])
            end
        end
        push!(gens, cpt(parent_axes, child_axis, tbl; atol=exact ? 0 : 1e-10))
    end
    return GradedCredalKernel(gens, grade)
end

function CategoricalDecisionAnalysis.with_error(p::DecisionPipeline,
                                                target::Symbol,
                                                fine_fit,
                                                discrete_fit::BNL.DiscreteBNFit,
                                                disc::BNL.DiscretizationResult;
                                                kwargs...)
    cb = BNL.discretization_coarsening_bound(fine_fit, discrete_fit, disc; kwargs...)
    return with_error(p, target => cb)
end

function CategoricalDecisionAnalysis.observation_pipeline(cbn::BNL.CredalBNFit,
                                                          query::Symbol,
                                                          channel::FiniteKernel,
                                                          payoff::PayoffTable;
                                                          evidence::AbstractDict{Symbol,
                                                                                 Symbol}=Dict{Symbol,
                                                                                              Symbol}(),
                                                          observe::Bool=true,
                                                          name::Symbol=:credal_bn_pipeline)
    cs = BNL.credal_marginal_set(cbn, query; evidence=evidence)
    return observation_pipeline(cs, channel, payoff; observe=observe, name=name)
end

end # module CategoricalDecisionAnalysisBNLearningExt
