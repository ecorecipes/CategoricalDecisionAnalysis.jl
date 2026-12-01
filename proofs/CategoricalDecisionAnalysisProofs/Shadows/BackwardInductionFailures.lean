import CategoricalDecisionAnalysisProofs.Finite.BackwardInductionFails

/-!
# SA-PASS shadow module: Rockafellar–Uryasev CVaR global optimality and failure of backward induction

Claim `cda.backward-induction-failures`, from `Finite/BackwardInductionFails.lean`.
Decomposes C7c into three atomic shadows: global Rockafellar–Uryasev optimality of `cvar`
over all thresholds `t : K`, strict suboptimality of CVaR backward induction with failure of
the two-step algebra law, and strict suboptimality of minimax-regret backward induction.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.BackwardInductionFailures

open DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {ι K : Type} [Fintype ι] [Nonempty ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (α : K) (p x : ι → K),
      0 < α → α ≤ 1 → NormalisedPrior p →
      (∀ t : K, cvarObj x p α t ≤ cvar α p x) ∧ (∃ t : K, cvarObj x p α t = cvar α p x)) ∧
  ((cvarStageScore 0 = 1 ∧ cvarStageScore 1 = 4/3) ∧
   (∀ π : Fin 2 → Fin 2, (∀ x₁ a₂, cvarStageScore a₂ ≤ cvarStageScore (π x₁)) →
     cvarFlatValue π < cvarFlatValue cvarBetterPolicy) ∧
   (cvar (3/4) fairCoin (fun x₁ => cvarReward₁ x₁ + cvarStageScore (cvarBetterPolicy x₁)) = 41/9 ∧
     cvarFlatValue cvarBetterPolicy = 5)) ∧
  ((maxRegret regretStageTwo 0 = 3 ∧ maxRegret regretStageTwo 1 = 4) ∧
   (maxRegret regretStageOne 0 = 10 ∧ maxRegret regretStageOne 1 = 9) ∧
   maxRegret regretPlans 1 = 9 ∧ minimaxRegretValue regretPlans = 6 ∧
   IsMinimaxRegret regretPlans 2)

/-- For `0 < α ≤ 1` and normalised `p`, `cvar α p x` is the exact unconstrained Rockafellar–Uryasev supremum over all `t : K`. -/
abbrev Shadow1 : Prop :=
  ∀ {ι K : Type} [Fintype ι] [Nonempty ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (p x : ι → K),
    0 < α → α ≤ 1 → NormalisedPrior p →
    (∀ t : K, cvarObj x p α t ≤ cvar α p x) ∧ (∃ t : K, cvarObj x p α t = cvar α p x)

/-- C7c (CVaR): every backward-optimal policy has flat CVaR strictly below `cvarBetterPolicy`, and two-step CVaR (`41/9`) fails the algebra law against flat CVaR (`5`). -/
abbrev Shadow2 : Prop :=
  (cvarStageScore 0 = 1 ∧ cvarStageScore 1 = 4/3) ∧
  (∀ π : Fin 2 → Fin 2, (∀ x₁ a₂, cvarStageScore a₂ ≤ cvarStageScore (π x₁)) →
    cvarFlatValue π < cvarFlatValue cvarBetterPolicy) ∧
  (cvar (3/4) fairCoin (fun x₁ => cvarReward₁ x₁ + cvarStageScore (cvarBetterPolicy x₁)) = 41/9 ∧
    cvarFlatValue cvarBetterPolicy = 5)

/-- C7c (MinimaxRegret): backward induction chooses plan 1 (full-menu max regret `9`), strictly worse than plan 2 (minimax regret `6`). -/
abbrev Shadow3 : Prop :=
  (maxRegret regretStageTwo 0 = 3 ∧ maxRegret regretStageTwo 1 = 4) ∧
  (maxRegret regretStageOne 0 = 10 ∧ maxRegret regretStageOne 1 = 9) ∧
  maxRegret regretPlans 1 = 9 ∧ minimaxRegretValue regretPlans = 6 ∧
  IsMinimaxRegret regretPlans 2

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

/-- SA-PASS anchor: `Finite/BackwardInductionFails.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ⟨cvar_stage_strict, cvar_backward_induction_suboptimal, cvar_two_step_ne_one_step⟩,
    minimaxRegret_backward_induction_suboptimal⟩
  intro ι K _ _ _ _ _ α p x hα0 hα1 hp1
  exact ⟨fun t => cvarObj_le_cvar hα0 hα1 hp1 x t, exists_cvarObj_eq_cvar α p x⟩

end CategoricalDecisionAnalysisProofs.Shadows.BackwardInductionFailures
