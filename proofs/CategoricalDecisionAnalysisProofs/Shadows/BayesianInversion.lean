import CategoricalDecisionAnalysisProofs.Finite.Inversion

/-!
# SA-PASS shadow module: Compositional Bayesian inversion on the support

Claim `cda.bayesian-inversion`, from `Finite/Inversion.lean`.
Decomposes C3 into three atomic shadows: division-free composition of unnormalised joint
inverses, support-explicit zero-evidence behaviour and normaliser product identity, and
exact kernel composition of normalised Bayesian posteriors.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.BayesianInversion

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : X → K) (f : X → Y → K) (g : Y → Z → K),
      (∀ y, ∑ x, jointInverse p f y x = push p f y) ∧
      (∀ z x, jointInverse p (garble f g) z x = ∑ y, g y z * jointInverse p f y x)) ∧
  (∀ {X Y K : Type} [Fintype X] [Fintype Y]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : X → K) (f : X → Y → K),
      NonnegPrior p → NonnegKernel f →
      (∀ y x, push p f y = 0 → jointInverse p f y x = 0 ∧ posterior p f y x = 0) ∧
      (∀ y x, push p f y * posterior p f y x = jointInverse p f y x)) ∧
  (∀ {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : X → K) (f : X → Y → K) (g : Y → Z → K),
      NonnegPrior p → NonnegKernel f →
      posterior p (garble f g) = garble (posterior (push p f) g) (posterior p f) ∧
      (∀ z, push p (garble f g) z ≠ 0 →
        ∑ x, garble (posterior (push p f) g) (posterior p f) z x = 1))

/-- Unnormalised joint inverse rows sum to evidence probabilities and compose without division. -/
abbrev Shadow1 : Prop :=
  ∀ {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : X → K) (f : X → Y → K) (g : Y → Z → K),
    (∀ y, ∑ x, jointInverse p f y x = push p f y) ∧
    (∀ z x, jointInverse p (garble f g) z x = ∑ y, g y z * jointInverse p f y x)

/-- Zero-probability evidence has zero joint and posterior rows, and `P(y) · posterior(y, x) = jointInverse(y, x)` everywhere. -/
abbrev Shadow2 : Prop :=
  ∀ {X Y K : Type} [Fintype X] [Fintype Y]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : X → K) (f : X → Y → K),
    NonnegPrior p → NonnegKernel f →
    (∀ y x, push p f y = 0 → jointInverse p f y x = 0 ∧ posterior p f y x = 0) ∧
    (∀ y x, push p f y * posterior p f y x = jointInverse p f y x)

/-- C3: Bayesian inversion composes (`posterior p (f ; g) = posterior (push p f) g ; posterior p f`) and is normalised on positive-probability evidence. -/
abbrev Shadow3 : Prop :=
  ∀ {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : X → K) (f : X → Y → K) (g : Y → Z → K),
    NonnegPrior p → NonnegKernel f →
    posterior p (garble f g) = garble (posterior (push p f) g) (posterior p f) ∧
    (∀ z, push p (garble f g) z ≠ 0 →
      ∑ x, garble (posterior (push p f) g) (posterior p f) z x = 1)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

/-- SA-PASS anchor: `Finite/Inversion.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z K _ _ _ _ _ _ p f g
    exact ⟨fun y => sum_jointInverse p f y, fun z x => jointInverse_garble p f g z x⟩
  · intro X Y K _ _ _ _ _ p f hp hf
    exact ⟨fun _ x h => ⟨jointInverse_eq_zero hp hf h x, posterior_eq_zero p f h x⟩,
      fun y x => signalProbability_mul_posterior hp hf y x⟩
  · intro X Y Z K _ _ _ _ _ _ p f g hp hf
    exact ⟨posterior_garble hp hf g, fun _ h => posterior_garble_normalised hp hf g h⟩

end CategoricalDecisionAnalysisProofs.Shadows.BayesianInversion
