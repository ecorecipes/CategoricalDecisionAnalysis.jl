import CategoricalDecisionAnalysisProofs.Finite.StructuralVOI

/-!
# SA-PASS shadow module: Soundness of structural zero-VOI (`observation_can_matter`)

Claim `cda.structural-zero-voi`, from `Finite/StructuralVOI.lean`.
Separates bidirectional Blackwell equivalence of conditionally independent extensions,
value-of-information invariance and zero marginal EVSI, and the duplicate-wire and
state-independent-wire corollaries.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.StructuralZeroVOI

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {Θ W Z K : Type} [Fintype Θ] [Fintype W] [DecidableEq W] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (eW : Θ → W → K) (g : W → Z → K),
      StochasticKernel g →
      IsGarblingOf (fun θ (p : W × Z) => eW θ p.1 * g p.1 p.2) eW ∧
      IsGarblingOf eW (fun θ (p : W × Z) => eW θ p.1 * g p.1 p.2)) ∧
  (∀ {A Θ W Z K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype W] [DecidableEq W]
      [Fintype Z] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K) (g : W → Z → K),
      StochasticKernel g →
      valueWithInformation u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) =
        valueWithInformation u p eW ∧
      evsi u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) = evsi u p eW ∧
      evsi u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) - evsi u p eW = 0) ∧
  (∀ {A Θ W Z K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype W] [DecidableEq W]
      [Fintype Z] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K) (q : Z → K),
      evsi u p (fun θ (r : W × W) => eW θ r.1 * deterministic id r.1 r.2) = evsi u p eW ∧
      ((∀ z, 0 ≤ q z) → ∑ z, q z = 1 → evsi u p (fun _ z => q z) = 0))

/-- Bidirectional Blackwell equivalence: a conditionally independent extension `eW · g` garbles `eW` and vice versa. -/
abbrev Shadow1 : Prop :=
  ∀ {Θ W Z K : Type} [Fintype Θ] [Fintype W] [DecidableEq W] [Fintype Z]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (eW : Θ → W → K) (g : W → Z → K),
    StochasticKernel g →
    IsGarblingOf (fun θ (p : W × Z) => eW θ p.1 * g p.1 p.2) eW ∧
    IsGarblingOf eW (fun θ (p : W × Z) => eW θ p.1 * g p.1 p.2)

/-- Observing a d-separated (conditionally independent) wire leaves `valueWithInformation` and `evsi` unchanged (zero marginal VOI). -/
abbrev Shadow2 : Prop :=
  ∀ {A Θ W Z K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype W] [DecidableEq W]
    [Fintype Z] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K) (g : W → Z → K),
    StochasticKernel g →
    valueWithInformation u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) =
      valueWithInformation u p eW ∧
    evsi u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) = evsi u p eW ∧
    evsi u p (fun θ (q : W × Z) => eW θ q.1 * g q.1 q.2) - evsi u p eW = 0

/-- Duplicate observations leave EVSI invariant, and state-independent observations have EVSI identically zero. -/
abbrev Shadow3 : Prop :=
  ∀ {A Θ W Z K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype W] [DecidableEq W]
    [Fintype Z] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (eW : Θ → W → K) (q : Z → K),
    evsi u p (fun θ (r : W × W) => eW θ r.1 * deterministic id r.1 r.2) = evsi u p eW ∧
    ((∀ z, 0 ≤ q z) → ∑ z, q z = 1 → evsi u p (fun _ z => q z) = 0)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

/-- SA-PASS anchor: `Finite/StructuralVOI.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_⟩
  · intro Θ W Z K _ _ _ _ _ _ _ eW _ hg
    exact ⟨isGarblingOf_condIndep eW hg, isGarblingOf_marginal_of_condIndep eW hg⟩
  · intro A Θ W Z K _ _ _ _ _ _ _ _ _ u p eW _ hg
    exact ⟨valueWithInformation_condIndep_eq u p eW hg,
      evsi_condIndep_eq u p eW hg,
      evsi_marginal_zero_of_condIndep u p eW hg⟩
  · intro A Θ W Z K _ _ _ _ _ _ _ _ _ u p eW _
    exact ⟨evsi_duplicate_eq u p eW, fun hq0 hq1 => evsi_independent_eq_zero u p hq0 hq1⟩

end CategoricalDecisionAnalysisProofs.Shadows.StructuralZeroVOI
