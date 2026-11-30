module CategoricalDecisionAnalysisElicitationExt

using CategoricalDecisionAnalysis
using CategoricalDecisionAnalysis: FiniteAxis, FiniteSpace, FiniteKernel,
                                   FiniteDistribution, CredalHull, CredalSet,
                                   PayoffTable, DecisionPipeline, with_error,
                                   observation_pipeline, belief_value
using FiniteKernels: cpt
import ResilienceCore as RC
import ExpertElicitation as EE

function CategoricalDecisionAnalysis.finite_kernel(ecpt::EE.ElicitedCPT; atol::Real=1e-10)
    parent_axes = [FiniteAxis(n, copy(s))
                   for (n, s) in zip(ecpt.parent_names, ecpt.parent_states)]
    child_axis = FiniteAxis(ecpt.child_name, copy(ecpt.child_states))
    return cpt(parent_axes, child_axis, ecpt.table; atol=atol)
end

function CategoricalDecisionAnalysis.belief_value(pool::EE.LinearPool,
                                                  grid::AbstractVector{<:Real};
                                                  state_labels=nothing,
                                                  method::Symbol=:auto)
    cs = EE.experts_to_credal_set(pool.components, grid;
                                  state_labels=state_labels, method=method)
    return belief_value(cs)
end

function CategoricalDecisionAnalysis.with_error(p::DecisionPipeline,
                                                target::Symbol,
                                                pool::Union{EE.LinearPool,
                                                            EE.LogarithmicPool};
                                                metric::Symbol=:tv)
    cb = RC.coarsening_bound(pool; metric=metric)
    return with_error(p, target => cb)
end

function CategoricalDecisionAnalysis.observation_pipeline(pool::EE.LinearPool,
                                                          grid::AbstractVector{<:Real},
                                                          channel::FiniteKernel,
                                                          payoff::PayoffTable;
                                                          state_labels=nothing,
                                                          method::Symbol=:auto,
                                                          observe::Bool=true,
                                                          attach_disagreement::Bool=true,
                                                          name::Symbol=:elicited_credal_pipeline)
    labels = state_labels === nothing ? copy(payoff.states) : state_labels
    cs = EE.experts_to_credal_set(pool.components, grid;
                                  state_labels=labels, method=method)
    pipe = observation_pipeline(cs, channel, payoff; observe=observe, name=name)
    if attach_disagreement
        pipe = with_error(pipe, :prior => RC.coarsening_bound(pool; metric=:tv))
    end
    return pipe
end

end # module CategoricalDecisionAnalysisElicitationExt
