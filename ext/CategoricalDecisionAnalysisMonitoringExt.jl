module CategoricalDecisionAnalysisMonitoringExt

using CategoricalDecisionAnalysis
using CategoricalDecisionAnalysis: FiniteAxis, FiniteSpace, FiniteKernel, Experiment,
                                   FiniteBelief, AbstractBelief, PayoffTable,
                                   DecisionPipeline, with_error
import ResilienceCore as RC
import EcologicalMonitoring as EM

function _ch_to_fk(ch::EM.ObservationChannel{T};
                   atol::Real=(T <: Rational || T <: Integer) ? 0 : 1e-12) where {T<:Real}
    return FiniteKernel(FiniteSpace(FiniteAxis(ch.state_name, copy(ch.states))),
                        FiniteSpace(FiniteAxis(ch.obs_name, copy(ch.observations))),
                        copy(ch.likelihood); atol=atol)
end

function _ch_to_exp(ch::EM.ObservationChannel{T}; cost::Real=zero(T),
                    atol::Real=(T <: Rational || T <: Integer) ? 0 : 1e-12) where {T<:Real}
    return Experiment(copy(ch.likelihood); signals=copy(ch.observations),
                      states=copy(ch.states), cost=cost, atol=atol)
end

function CategoricalDecisionAnalysis.finite_kernel(ch::EM.ObservationChannel{T};
                                                   atol::Real=(T <: Rational ||
                                                               T <: Integer) ? 0 : 1e-12) where {T<:Real}
    return _ch_to_fk(ch; atol=atol)
end

function CategoricalDecisionAnalysis.observation_pipeline(prior::Union{AbstractBelief,
                                                                       AbstractVector{<:Real}},
                                                          ch::EM.ObservationChannel,
                                                          payoff::PayoffTable;
                                                          observe::Bool=true,
                                                          coarsening_bound::Union{Nothing,
                                                                                  RC.CoarseningBound}=nothing,
                                                          name::Symbol=:monitoring_pipeline)
    fk = _ch_to_fk(ch)
    pipe = CategoricalDecisionAnalysis.observation_pipeline(prior, fk, payoff;
                                                            observe=observe, name=name)
    if coarsening_bound !== nothing
        pipe = with_error(pipe, :observe => coarsening_bound)
    end
    return pipe
end

function CategoricalDecisionAnalysis.bayesian_inverse(prior::Union{FiniteBelief,
                                                                   AbstractVector{<:Real}},
                                                      ch::EM.ObservationChannel)
    p = prior isa FiniteBelief ? prior : FiniteBelief(copy(ch.states), collect(prior))
    return CategoricalDecisionAnalysis.bayesian_inverse(p, _ch_to_exp(ch))
end

function CategoricalDecisionAnalysis.is_garbling(coarse::EM.ObservationChannel,
                                                 fine::EM.ObservationChannel; kwargs...)
    return CategoricalDecisionAnalysis.is_garbling(_ch_to_exp(coarse), _ch_to_exp(fine);
                                                   kwargs...)
end

function CategoricalDecisionAnalysis.information_distance(ch1::EM.ObservationChannel,
                                                          ch2::EM.ObservationChannel;
                                                          kwargs...)
    return CategoricalDecisionAnalysis.information_distance(_ch_to_exp(ch1),
                                                            _ch_to_exp(ch2);
                                                            kwargs...)
end

function CategoricalDecisionAnalysis.deficiency_lower_bound_model(ch1::EM.ObservationChannel,
                                                                  ch2::EM.ObservationChannel)
    return CategoricalDecisionAnalysis.deficiency_lower_bound_model(_ch_to_exp(ch1),
                                                                    _ch_to_exp(ch2))
end

function CategoricalDecisionAnalysis.export_deficiency_lower_bound_witness(dest,
                                                                           ch1::EM.ObservationChannel,
                                                                           ch2::EM.ObservationChannel;
                                                                           kwargs...)
    return CategoricalDecisionAnalysis.export_deficiency_lower_bound_witness(dest,
                                                                             _ch_to_exp(ch1),
                                                                             _ch_to_exp(ch2);
                                                                             kwargs...)
end

end # module CategoricalDecisionAnalysisMonitoringExt
