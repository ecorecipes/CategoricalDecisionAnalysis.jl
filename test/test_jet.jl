using JET
using CategoricalDecisionAnalysis
using Test

@testset "JET static analysis" begin
    JET.test_package(CategoricalDecisionAnalysis; target_modules = (CategoricalDecisionAnalysis,), toplevel_logger = nothing)
end
