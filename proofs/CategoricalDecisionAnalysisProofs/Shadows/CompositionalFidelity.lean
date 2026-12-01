import CategoricalDecisionAnalysisProofs.Finite.KernelFidelity

/-!
# SA-PASS shadow module: Compositional fidelity bounds for sequential, chain, and tensor pipelines

Claim `cda.compositional-fidelity`, from `Finite/KernelFidelity.lean`.
Decomposes T11 into four independent shadows: kernel distance metric properties and pushforward
stability, sequential composition and chain error additivity, monoidal tensor error additivity,
and diagrammatic `2 B · Σ ε` decision-loss bounds.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.CompositionalFidelity

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {X Y K : Type} [Fintype X] [Nonempty X] [Fintype Y]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (f f' : X → Y → K) (p p' : X → K) (ε : K),
      0 ≤ kernelDistance f f' ∧
      (kernelDistance f f' = 0 ↔ f = f') ∧
      (StochasticKernel f → NonnegPrior p' → (∀ x, totalVariation (f x) (f' x) ≤ ε) →
        totalVariation (push p f) (push p' f') ≤ totalVariation p p' + ε * ∑ x, p' x)) ∧
  ((∀ {X Y Z K : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (f f' : X → Y → K) (g g' : Y → Z → K),
        StochasticKernel g → StochasticKernel f' →
        kernelDistance (garble f g) (garble f' g') ≤ kernelDistance f f' + kernelDistance g g') ∧
   (∀ {X K : Type} [Fintype X] [DecidableEq X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (boxes : List ((X → X → K) × (X → X → K) × K)),
        (∀ b ∈ boxes, StochasticKernel b.1 ∧ StochasticKernel b.2.1 ∧
          ∀ x, totalVariation (b.1 x) (b.2.1 x) ≤ b.2.2) →
        ∀ x, totalVariation (chain (boxes.map fun b => b.1) x)
          (chain (boxes.map fun b => b.2.1) x) ≤ (boxes.map fun b => b.2.2).sum)) ∧
  (∀ {X₁ X₂ Y₁ Y₂ K : Type} [Fintype X₁] [Nonempty X₁] [Fintype X₂] [Nonempty X₂]
      [Fintype Y₁] [Fintype Y₂] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (f f' : X₁ → Y₁ → K) (g g' : X₂ → Y₂ → K) (p p' : X₁ → K) (q q' : X₂ → K),
      (NonnegPrior q → NormalisedPrior q → NonnegPrior p' → NormalisedPrior p' →
        totalVariation (tensorVec p q) (tensorVec p' q') ≤
          totalVariation p p' + totalVariation q q') ∧
      (StochasticKernel g → StochasticKernel f' →
        kernelDistance (tensorKernel f g) (tensorKernel f' g') ≤
          kernelDistance f f' + kernelDistance g g')) ∧
  ((∀ {A X Y Z K : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype Y] [Fintype Z]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (u : A → Z → K) (p₀ p₀' : X → K) (f f' : X → Y → K) (g g' : Y → Z → K) (a : A)
        (B ε₀ ε₁ ε₂ : K),
        NormalisedPrior p₀ → NonnegPrior p₀' → NormalisedPrior p₀' →
        StochasticKernel f → StochasticKernel f' → StochasticKernel g → NormalisedKernel g' →
        0 ≤ B → (∀ a z z', u a z - u a z' ≤ B) →
        totalVariation p₀ p₀' ≤ ε₀ →
        (∀ x, totalVariation (f x) (f' x) ≤ ε₁) →
        (∀ y, totalVariation (g y) (g' y) ≤ ε₂) →
        IsBayes u (push p₀' (garble f' g')) a →
        actNowValue u (push p₀ (garble f g)) - expectedUtility u (push p₀ (garble f g)) a ≤
          2 * B * (ε₀ + ε₁ + ε₂)) ∧
   (∀ {A X K : Type} [Fintype A] [Nonempty A] [Fintype X] [DecidableEq X]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (u : A → X → K) (p₀ p₀' : X → K)
        (boxes : List ((X → X → K) × (X → X → K) × K)) (a : A) (B ε₀ : K),
        NormalisedPrior p₀ → NonnegPrior p₀' → NormalisedPrior p₀' →
        (∀ b ∈ boxes, StochasticKernel b.1 ∧ StochasticKernel b.2.1 ∧
          ∀ x, totalVariation (b.1 x) (b.2.1 x) ≤ b.2.2) →
        0 ≤ B → (∀ a x x', u a x - u a x' ≤ B) →
        totalVariation p₀ p₀' ≤ ε₀ →
        IsBayes u (push p₀' (chain (boxes.map fun b => b.2.1))) a →
        actNowValue u (push p₀ (chain (boxes.map fun b => b.1))) -
          expectedUtility u (push p₀ (chain (boxes.map fun b => b.1))) a ≤
          2 * B * (ε₀ + (boxes.map fun b => b.2.2).sum)) ∧
   (∀ {A X Y K : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype Y]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (u : A → X × Y → K) (p p' : X → K) (q q' : Y → K) (a : A) (B ε₁ ε₂ : K),
        NormalisedPrior p → NonnegPrior p' → NormalisedPrior p' →
        NonnegPrior q → NormalisedPrior q → NormalisedPrior q' →
        0 ≤ B → (∀ a t t', u a t - u a t' ≤ B) →
        totalVariation p p' ≤ ε₁ → totalVariation q q' ≤ ε₂ →
        IsBayes u (tensorVec p' q') a →
        actNowValue u (tensorVec p q) - expectedUtility u (tensorVec p q) a ≤
          2 * B * (ε₁ + ε₂)))

/-- `kernelDistance` is nonnegative and definite, and pushforward error obeys `TV(p;g, p';g') ≤ TV(p,p') + ε · Σ p'`. -/
abbrev Shadow1 : Prop :=
  ∀ {X Y K : Type} [Fintype X] [Nonempty X] [Fintype Y]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f f' : X → Y → K) (p p' : X → K) (ε : K),
    0 ≤ kernelDistance f f' ∧
    (kernelDistance f f' = 0 ↔ f = f') ∧
    (StochasticKernel f → NonnegPrior p' → (∀ x, totalVariation (f x) (f' x) ≤ ε) →
      totalVariation (push p f) (push p' f') ≤ totalVariation p p' + ε * ∑ x, p' x)

/-- T11 sequential composition and chain sub-additivity: total-variation kernel errors add along `garble` and `chain`. -/
abbrev Shadow2 : Prop :=
  (∀ {X Y Z K : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (f f' : X → Y → K) (g g' : Y → Z → K),
      StochasticKernel g → StochasticKernel f' →
      kernelDistance (garble f g) (garble f' g') ≤ kernelDistance f f' + kernelDistance g g') ∧
  (∀ {X K : Type} [Fintype X] [DecidableEq X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (boxes : List ((X → X → K) × (X → X → K) × K)),
      (∀ b ∈ boxes, StochasticKernel b.1 ∧ StochasticKernel b.2.1 ∧
        ∀ x, totalVariation (b.1 x) (b.2.1 x) ≤ b.2.2) →
      ∀ x, totalVariation (chain (boxes.map fun b => b.1) x)
        (chain (boxes.map fun b => b.2.1) x) ≤ (boxes.map fun b => b.2.2).sum)

/-- T11 parallel tensor sub-additivity: errors add across `tensorVec` and `tensorKernel`. -/
abbrev Shadow3 : Prop :=
  ∀ {X₁ X₂ Y₁ Y₂ K : Type} [Fintype X₁] [Nonempty X₁] [Fintype X₂] [Nonempty X₂]
    [Fintype Y₁] [Fintype Y₂] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f f' : X₁ → Y₁ → K) (g g' : X₂ → Y₂ → K) (p p' : X₁ → K) (q q' : X₂ → K),
    (NonnegPrior q → NormalisedPrior q → NonnegPrior p' → NormalisedPrior p' →
      totalVariation (tensorVec p q) (tensorVec p' q') ≤
        totalVariation p p' + totalVariation q q') ∧
    (StochasticKernel g → StochasticKernel f' →
      kernelDistance (tensorKernel f g) (tensorKernel f' g') ≤
        kernelDistance f f' + kernelDistance g g')

/-- T11 diagrammatic decision-loss bounds (`2 B · Σ ε`) for two-box composition, arbitrary chains, and tensor beliefs. -/
abbrev Shadow4 : Prop :=
  (∀ {A X Y Z K : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype Y] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Z → K) (p₀ p₀' : X → K) (f f' : X → Y → K) (g g' : Y → Z → K) (a : A)
      (B ε₀ ε₁ ε₂ : K),
      NormalisedPrior p₀ → NonnegPrior p₀' → NormalisedPrior p₀' →
      StochasticKernel f → StochasticKernel f' → StochasticKernel g → NormalisedKernel g' →
      0 ≤ B → (∀ a z z', u a z - u a z' ≤ B) →
      totalVariation p₀ p₀' ≤ ε₀ →
      (∀ x, totalVariation (f x) (f' x) ≤ ε₁) →
      (∀ y, totalVariation (g y) (g' y) ≤ ε₂) →
      IsBayes u (push p₀' (garble f' g')) a →
      actNowValue u (push p₀ (garble f g)) - expectedUtility u (push p₀ (garble f g)) a ≤
        2 * B * (ε₀ + ε₁ + ε₂)) ∧
  (∀ {A X K : Type} [Fintype A] [Nonempty A] [Fintype X] [DecidableEq X]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → X → K) (p₀ p₀' : X → K)
      (boxes : List ((X → X → K) × (X → X → K) × K)) (a : A) (B ε₀ : K),
      NormalisedPrior p₀ → NonnegPrior p₀' → NormalisedPrior p₀' →
      (∀ b ∈ boxes, StochasticKernel b.1 ∧ StochasticKernel b.2.1 ∧
        ∀ x, totalVariation (b.1 x) (b.2.1 x) ≤ b.2.2) →
      0 ≤ B → (∀ a x x', u a x - u a x' ≤ B) →
      totalVariation p₀ p₀' ≤ ε₀ →
      IsBayes u (push p₀' (chain (boxes.map fun b => b.2.1))) a →
      actNowValue u (push p₀ (chain (boxes.map fun b => b.1))) -
        expectedUtility u (push p₀ (chain (boxes.map fun b => b.1))) a ≤
        2 * B * (ε₀ + (boxes.map fun b => b.2.2).sum)) ∧
  (∀ {A X Y K : Type} [Fintype A] [Nonempty A] [Fintype X] [Fintype Y]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → X × Y → K) (p p' : X → K) (q q' : Y → K) (a : A) (B ε₁ ε₂ : K),
      NormalisedPrior p → NonnegPrior p' → NormalisedPrior p' →
      NonnegPrior q → NormalisedPrior q → NormalisedPrior q' →
      0 ≤ B → (∀ a t t', u a t - u a t' ≤ B) →
      totalVariation p p' ≤ ε₁ → totalVariation q q' ≤ ε₂ →
      IsBayes u (tensorVec p' q') a →
      actNowValue u (tensorVec p q) - expectedUtility u (tensorVec p q) a ≤
        2 * B * (ε₁ + ε₂))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Finite/KernelFidelity.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro X Y K _ _ _ _ _ _ f f' p p' ε
    exact ⟨kernelDistance_nonneg f f', kernelDistance_eq_zero_iff f f',
      fun hf hp' hε => totalVariation_push_le hf hp' hε⟩
  · intro X Y Z K _ _ _ _ _ _ _ _ f f' g g' hg hf'
    exact kernelDistance_garble_le hg hf'
  · intro X K _ _ _ _ _ boxes h x
    exact totalVariation_chain_le boxes h x
  · intro X₁ X₂ Y₁ Y₂ K _ _ _ _ _ _ _ _ _ f f' g g' p p' q q'
    exact ⟨fun hq hq1 hp' hp'1 => totalVariation_tensorVec_le hq hq1 hp' hp'1,
      fun hg hf' => kernelDistance_tensorKernel_le hg hf'⟩
  · intro A X Y Z K _ _ _ _ _ _ _ _ u p₀ p₀' f f' g g' a B ε₀ ε₁ ε₂
      hp₀1 hp₀' hp₀'1 hf hf' hg hg' hB0 hB h₀ h₁ h₂ ha
    exact decision_loss_comp_le hp₀1 hp₀' hp₀'1 hf hf' hg hg' hB0 hB h₀ h₁ h₂ ha
  · intro A X K _ _ _ _ _ _ _ u p₀ p₀' boxes a B ε₀
      hp₀1 hp₀' hp₀'1 hboxes hB0 hB h₀ ha
    exact decision_loss_chain_le boxes hp₀1 hp₀' hp₀'1 hboxes hB0 hB h₀ ha
  · intro A X Y K _ _ _ _ _ _ _ u p p' q q' a B ε₁ ε₂
      hp1 hp' hp'1 hq hq1 hq'1 hB0 hB h₁ h₂ ha
    exact decision_loss_tensor_le hp1 hp' hp'1 hq hq1 hq'1 hB0 hB h₁ h₂ ha

end CategoricalDecisionAnalysisProofs.Shadows.CompositionalFidelity
