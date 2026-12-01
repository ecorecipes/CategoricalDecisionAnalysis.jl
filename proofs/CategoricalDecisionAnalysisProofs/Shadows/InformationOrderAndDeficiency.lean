import CategoricalDecisionAnalysisProofs.Finite.InformationOrder

/-!
# SA-PASS shadow module: Information preorders, Lipschitz continuity, and S1a Le Cam equivalence

Claim `cda.info-order-deficiency`, from `Finite/InformationOrder.lean`.
Decomposes C8 and S1a into four independent shadows: monotonicity on garbling and refinement
preorders, monotone embedding of labellings into experiments preserving VOI, two-sided
Lipschitz continuity in deficiency, and the full S1a equivalence characterising `ε`-deficiency
by uniform value gaps over `[0, 1]`-bounded decision problems.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.InformationOrderAndDeficiency

open DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {A Θ K : Type} [Fintype A] [Nonempty A] [Fintype Θ]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K),
      Monotone (fun e : Experiment Θ K => valueWithInformation u p e.kernel) ∧
      Monotone (fun e : Experiment Θ K => evsi u p e.kernel) ∧
      Monotone (fun f : Labelling Θ => evppi u p f.label) ∧
      Monotone (fun f : Labelling Θ => partialValue u p f.label)) ∧
  (∀ {A Θ K : Type} [Fintype A] [Nonempty A] [Fintype Θ]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K),
      Monotone (Labelling.toExperiment : Labelling Θ → Experiment Θ K) ∧
      (∀ f : Labelling Θ, evppi u p f.label = evsi u p (f.toExperiment (K := K)).kernel)) ∧
  (∀ {A Θ Z Z' K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Z] [Fintype Z']
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (e : Θ → Z → K) (e' : Θ → Z' → K) (δ B : K) (u : A → Θ → K) (p : Θ → K),
      IsDeficientWithin e e' δ → IsDeficientWithin e' e δ →
      NormalisedKernel e → NormalisedKernel e' →
      NonnegPrior p → NormalisedPrior p → (∀ θ a a', u a θ - u a' θ ≤ B) →
      |valueWithInformation u p e - valueWithInformation u p e'| ≤ B * δ) ∧
  (∀ {Θ Z Z' K : Type} [Fintype Θ] [Fintype Z] [Fintype Z'] [Nonempty Z']
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (e : Θ → Z → K) (e' : Θ → Z' → K) (ε : K),
      NormalisedKernel e → NormalisedKernel e' →
      (IsDeficientWithin e e' ε ↔
        ∀ (B : Type) [Fintype B] [Nonempty B] (u : B → Θ → K) (p : Θ → K),
          (∀ a θ, 0 ≤ u a θ ∧ u a θ ≤ 1) → NonnegPrior p → NormalisedPrior p →
            valueWithInformation u p e' ≤ valueWithInformation u p e + ε))

/-- C8: `valueWithInformation` and `evsi` are monotone on `Experiment`; `evppi` and `partialValue` are monotone on `Labelling`. -/
abbrev Shadow1 : Prop :=
  ∀ {A Θ K : Type} [Fintype A] [Nonempty A] [Fintype Θ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K),
    Monotone (fun e : Experiment Θ K => valueWithInformation u p e.kernel) ∧
    Monotone (fun e : Experiment Θ K => evsi u p e.kernel) ∧
    Monotone (fun f : Labelling Θ => evppi u p f.label) ∧
    Monotone (fun f : Labelling Θ => partialValue u p f.label)

/-- `Labelling.toExperiment` is a monotone embedding of refinement into garbling along which `evppi` equals `evsi`. -/
abbrev Shadow2 : Prop :=
  ∀ {A Θ K : Type} [Fintype A] [Nonempty A] [Fintype Θ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K),
    Monotone (Labelling.toExperiment : Labelling Θ → Experiment Θ K) ∧
    (∀ f : Labelling Θ, evppi u p f.label = evsi u p (f.toExperiment (K := K)).kernel)

/-- C8 Lipschitz enrichment: mutual `δ`-deficiency bounds `|valueWithInformation e - valueWithInformation e'| ≤ B · δ`. -/
abbrev Shadow3 : Prop :=
  ∀ {A Θ Z Z' K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Z] [Fintype Z']
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : Θ → Z → K) (e' : Θ → Z' → K) (δ B : K) (u : A → Θ → K) (p : Θ → K),
    IsDeficientWithin e e' δ → IsDeficientWithin e' e δ →
    NormalisedKernel e → NormalisedKernel e' →
    NonnegPrior p → NormalisedPrior p → (∀ θ a a', u a θ - u a' θ ≤ B) →
    |valueWithInformation u p e - valueWithInformation u p e'| ≤ B * δ

/-- S1a (Le Cam equivalence): `IsDeficientWithin e e' ε` iff the value gap over all `[0, 1]`-payoff problems is at most `ε`. -/
abbrev Shadow4 : Prop :=
  ∀ {Θ Z Z' K : Type} [Fintype Θ] [Fintype Z] [Fintype Z'] [Nonempty Z']
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : Θ → Z → K) (e' : Θ → Z' → K) (ε : K),
    NormalisedKernel e → NormalisedKernel e' →
    (IsDeficientWithin e e' ε ↔
      ∀ (B : Type) [Fintype B] [Nonempty B] (u : B → Θ → K) (p : Θ → K),
        (∀ a θ, 0 ≤ u a θ ∧ u a θ ≤ 1) → NonnegPrior p → NormalisedPrior p →
          valueWithInformation u p e' ≤ valueWithInformation u p e + ε)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Finite/InformationOrder.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A Θ K _ _ _ _ _ _ u p
    exact ⟨valueWithInformation_monotone u p, evsi_monotone u p,
      evppi_monotone u p, partialValue_monotone u p⟩
  · intro A Θ K _ _ _ _ _ _ u p
    exact ⟨Labelling.toExperiment_monotone, fun f => evppi_eq_evsi_toExperiment u p f⟩
  · intro A Θ Z Z' K _ _ _ _ _ _ _ _ e e' δ B u p h1 h2 he he' hp hp1 hB
    exact abs_valueWithInformation_sub_le h1 h2 he he' u hp hp1 hB
  · intro Θ Z Z' K _ _ _ _ _ _ _ e e' ε he he'
    exact isDeficientWithin_iff_forall_valueWithInformation_le he he' ε

end CategoricalDecisionAnalysisProofs.Shadows.InformationOrderAndDeficiency
