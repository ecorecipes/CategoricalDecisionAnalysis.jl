import CategoricalDecisionAnalysisProofs.Finite.Interchange

/-!
# SA-PASS shadow module: Affine algebra morphisms, lax/oplax convexity, and VOI as interchange gap

Claim `cda.interchange-affine-voi`, from `Finite/Interchange.lean`.
Splits C4 and C4b into four atomic shadows: affine characterisation of maps commuting with
expectation, equivalence of oplax/lax maps with convex/concave functions, convexity of `maxOver`
and nonnegativity/scaling of `interchangeGap`, and exact identification of EVPI, EVSI (joint
and posterior), and EVPPI as interchange gaps.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.InterchangeAndVOI

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {I K : Type} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (φ : K → K) (w x : I → K),
      (CommutesWithMix φ ↔ ∃ s b : K, ∀ y, φ y = s * y + b) ∧
      ((∃ s b : K, ∀ y, φ y = s * y + b) → ∑ i, w i = 1 →
        φ (mix w x) = mix w fun i => φ (x i))) ∧
  (∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (φ : K → K),
      (IsOplax φ ↔ ConvexOn K Set.univ φ) ∧
      (IsLax φ ↔ ConcaveOn K Set.univ φ) ∧
      (CommutesWithMix φ ↔ IsLax φ ∧ IsOplax φ)) ∧
  (∀ {A I K : Type} [Fintype A] [Nonempty A] [Fintype I]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (w : I → K) (W : I → A → K) (s : K) (b : I → K),
      ConvexOn K Set.univ (fun x : A → K => maxOver x) ∧
      ((∀ i, 0 ≤ w i) → 0 ≤ interchangeGap w W) ∧
      (0 ≤ s → interchangeGap w (fun i a => s * W i a + b i) = s * interchangeGap w W)) ∧
  (∀ {A Θ Z C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Z]
      [Fintype C] [DecidableEq C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (e : Θ → Z → K) (f : Θ → C),
      evpi u p = interchangeGap p (fun θ a => u a θ) ∧
      evppi u p f = interchangeGap (fun _ : C => (1 : K)) (signalValue u p (deterministic f)) ∧
      (NormalisedKernel e →
        evsi u p e = interchangeGap (fun _ : Z => (1 : K)) (signalValue u p e)) ∧
      (NonnegPrior p → StochasticKernel e →
        evsi u p e = interchangeGap (signalProbability p e)
          (fun z a => expectedUtility u (posterior p e z) a)))

/-- C4: Maps commuting with two-point expectation are exactly affine maps, and commute with all normalised finite expectations. -/
abbrev Shadow1 : Prop :=
  ∀ {I K : Type} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : K → K) (w x : I → K),
    (CommutesWithMix φ ↔ ∃ s b : K, ∀ y, φ y = s * y + b) ∧
    ((∃ s b : K, ∀ y, φ y = s * y + b) → ∑ i, w i = 1 →
      φ (mix w x) = mix w fun i => φ (x i))

/-- Oplax maps are convex functions, lax maps are concave functions, and commuting maps are both lax and oplax. -/
abbrev Shadow2 : Prop :=
  ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (φ : K → K),
    (IsOplax φ ↔ ConvexOn K Set.univ φ) ∧
    (IsLax φ ↔ ConcaveOn K Set.univ φ) ∧
    (CommutesWithMix φ ↔ IsLax φ ∧ IsOplax φ)

/-- `maxOver` is convex, `interchangeGap` is nonnegative for nonnegative weights, and scales linearly under positive affine transforms. -/
abbrev Shadow3 : Prop :=
  ∀ {A I K : Type} [Fintype A] [Nonempty A] [Fintype I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : I → K) (W : I → A → K) (s : K) (b : I → K),
    ConvexOn K Set.univ (fun x : A → K => maxOver x) ∧
    ((∀ i, 0 ≤ w i) → 0 ≤ interchangeGap w W) ∧
    (0 ≤ s → interchangeGap w (fun i a => s * W i a + b i) = s * interchangeGap w W)

/-- C4b: EVPI, EVPPI, joint-form EVSI, and posterior-form EVSI are exact instances of `interchangeGap`. -/
abbrev Shadow4 : Prop :=
  ∀ {A Θ Z C K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Z]
    [Fintype C] [DecidableEq C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : A → Θ → K) (p : Θ → K) (e : Θ → Z → K) (f : Θ → C),
    evpi u p = interchangeGap p (fun θ a => u a θ) ∧
    evppi u p f = interchangeGap (fun _ : C => (1 : K)) (signalValue u p (deterministic f)) ∧
    (NormalisedKernel e →
      evsi u p e = interchangeGap (fun _ : Z => (1 : K)) (signalValue u p e)) ∧
    (NonnegPrior p → StochasticKernel e →
      evsi u p e = interchangeGap (signalProbability p e)
        (fun z a => expectedUtility u (posterior p e z) a))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Finite/Interchange.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I K _ _ _ _ φ w x
    exact ⟨commutesWithMix_iff_affine φ, fun hφ hw => map_mix_of_affine hφ hw x⟩
  · intro K _ _ _ φ
    exact ⟨isOplax_iff_convexOn φ, isLax_iff_concaveOn φ, commutesWithMix_iff_isLax_and_isOplax φ⟩
  · intro A I K _ _ _ _ _ _ w W s b
    exact ⟨convexOn_maxOver, fun hw => interchangeGap_nonneg hw W,
      fun hs => interchangeGap_affine w W hs b⟩
  · intro A Θ Z C K _ _ _ _ _ _ _ _ _ u p e f
    exact ⟨evpi_eq_interchangeGap u p, evppi_eq_interchangeGap u p f,
      fun he => evsi_eq_interchangeGap u p he,
      fun hp he => evsi_eq_interchangeGap_posterior u hp he⟩

end CategoricalDecisionAnalysisProofs.Shadows.InterchangeAndVOI
