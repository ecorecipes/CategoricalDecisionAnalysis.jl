import CategoricalDecisionAnalysisProofs.Finite.CredalKernel
import CategoricalDecisionAnalysisProofs.Finite.SmoothAmbiguity

/-!
# SA-PASS shadow module: Credal kernels, coherent lower previsions, smooth ambiguity, and dominance selection

Claim `cda.credal-smooth-ambiguity`, from `Finite/CredalKernel.lean` and
`Finite/SmoothAmbiguity.lean`.
Splits C5 and the smooth-ambiguity structure map into four independent shadows: coherent lower
prevision axioms and generator pruning invariance, credal kernel composition functoriality with
looseness and non-commutativity witnesses, smooth ambiguity map axioms, and generator sensitivity,
algebra-law failure, and stochastic-dominance rule selection.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.CredalAndSmoothAmbiguity

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {Θ I K : Type} [Fintype Θ] [Fintype I] [Nonempty I] [DecidableEq I]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (P : I → Θ → K) (x y : Θ → K) (s t c : K),
      (∀ w : I → K, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        lowerExpectation P x ≤ ∑ θ, mixture w P θ * x θ) ∧
      (∃ i, lowerExpectation P x = ∑ θ, P i θ * x θ) ∧
      lowerExpectation P x + lowerExpectation P y ≤ lowerExpectation P (fun θ => x θ + y θ) ∧
      (0 ≤ s → lowerExpectation P (fun θ => s * x θ) = s * lowerExpectation P x) ∧
      (0 ≤ t → t ≤ 1 →
        (1 - t) * lowerExpectation P x + t * lowerExpectation P y ≤
          lowerExpectation P (fun θ => (1 - t) * x θ + t * y θ)) ∧
      ((∀ i θ, 0 ≤ P i θ) → (∀ θ, x θ ≤ y θ) → lowerExpectation P x ≤ lowerExpectation P y) ∧
      ((∀ i, ∑ θ, P i θ = 1) → lowerExpectation P (fun θ => x θ + c) = lowerExpectation P x + c) ∧
      (∀ (k : I) [Nonempty {i : I // i ≠ k}], IsRedundantGenerator P k →
        lowerExpectation (fun j : {i : I // i ≠ k} => P j.1) x = lowerExpectation P x)) ∧
  ((∀ {I J X Y Z K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
        [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (F : X → I → Y → K) (G : Y → J → Z → K) (u : Z → K),
        ((∀ x i y, 0 ≤ F x i y) →
          lowerPullback (credalComp F G) u = lowerPullback F (lowerPullback G u)) ∧
        (∀ i j x, lowerPullback (credalComp F G) u x ≤
          pullbackD (garble (fun x => F x i) fun y => G y j) u x)) ∧
   ((∀ j, pullbackD (garble (fun x => coinKernel x ()) fun y => keepOrFlip y j) payOne () = 1/2) ∧
      lowerPullback (credalComp coinKernel keepOrFlip) payOne () = 0) ∧
   (lowerExpectation (credalTensorLeft coinSet pointSet) agree = 0 ∧
      lowerExpectation (credalTensorRight coinSet pointSet) agree = 1/2)) ∧
  (∀ {Θ I : Type} [Fintype Θ] [Nonempty Θ] [Fintype I] [Nonempty I]
      (η : ℝ) (μ : I → ℝ) (P : I → Θ → ℝ) (x y : Θ → ℝ) (c t : ℝ),
      0 < η → NonnegPrior μ → NormalisedPrior μ →
      (∀ i, NonnegPrior (P i)) → (∀ i, NormalisedPrior (P i)) →
      lowerExpectation P x ≤ expSmoothAmbiguity η μ P x ∧
      expSmoothAmbiguity η μ P x ≤ ∑ θ, mixture μ P θ * x θ ∧
      ((∀ θ, x θ ≤ y θ) → expSmoothAmbiguity η μ P x ≤ expSmoothAmbiguity η μ P y) ∧
      expSmoothAmbiguity η μ P (fun θ => x θ + c) = expSmoothAmbiguity η μ P x + c ∧
      expSmoothAmbiguity η μ P (fun _ => c) = c ∧
      (0 ≤ t → t ≤ 1 →
        (1 - t) * expSmoothAmbiguity η μ P x + t * expSmoothAmbiguity η μ P y ≤
          expSmoothAmbiguity η μ P (fun θ => (1 - t) * x θ + t * y θ))) ∧
  ((lowerExpectation twoPointGens zeroTwoGamble = lowerExpectation threePointGens zeroTwoGamble ∧
      expSmoothAmbiguity 1 (fun _ : Fin 2 => (1 : ℝ) / 2) twoPointGens zeroTwoGamble <
        expSmoothAmbiguity 1 (fun _ : Fin 3 => (1 : ℝ) / 3) threePointGens zeroTwoGamble) ∧
   (expSmoothAmbiguity 1 (fun _ : Unit => (1 : ℝ)) (smoothStageOne ())
        (fun y => expSmoothAmbiguity 1 (fun _ : Fin 2 => (1 : ℝ) / 2) (smoothStageTwo y)
          zeroTwoGamble) <
      expSmoothAmbiguity 1 (fun _ : Unit × (Fin 2 → Fin 2) => (1 : ℝ) / 4)
        (credalComp smoothStageOne smoothStageTwo ()) zeroTwoGamble) ∧
   (∀ {A Θ K : Type} [Fintype A] [Nonempty A] [Fintype Θ]
        [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (u : A → Θ → K) (p : Θ → K),
        (∃ a, IsFSDUndominated u p a) ∧
        (∃ a, IsSSDUndominated u p a) ∧
        (NormalisedPrior p → ∀ a, IsSSDUndominated u p a → IsFSDUndominated u p a)))

/-- C5 coherent lower prevision axioms: generator attainment, superadditivity, positive homogeneity, concavity, monotonicity, constant additivity, and pruning invariance. -/
abbrev Shadow1 : Prop :=
  ∀ {Θ I K : Type} [Fintype Θ] [Fintype I] [Nonempty I] [DecidableEq I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : I → Θ → K) (x y : Θ → K) (s t c : K),
    (∀ w : I → K, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      lowerExpectation P x ≤ ∑ θ, mixture w P θ * x θ) ∧
    (∃ i, lowerExpectation P x = ∑ θ, P i θ * x θ) ∧
    lowerExpectation P x + lowerExpectation P y ≤ lowerExpectation P (fun θ => x θ + y θ) ∧
    (0 ≤ s → lowerExpectation P (fun θ => s * x θ) = s * lowerExpectation P x) ∧
    (0 ≤ t → t ≤ 1 →
      (1 - t) * lowerExpectation P x + t * lowerExpectation P y ≤
        lowerExpectation P (fun θ => (1 - t) * x θ + t * y θ)) ∧
    ((∀ i θ, 0 ≤ P i θ) → (∀ θ, x θ ≤ y θ) → lowerExpectation P x ≤ lowerExpectation P y) ∧
    ((∀ i, ∑ θ, P i θ = 1) → lowerExpectation P (fun θ => x θ + c) = lowerExpectation P x + c) ∧
    (∀ (k : I) [Nonempty {i : I // i ≠ k}], IsRedundantGenerator P k →
      lowerExpectation (fun j : {i : I // i ≠ k} => P j.1) x = lowerExpectation P x)

/-- C5 credal kernels: functorial lower pullback and soundness bound, strict looseness of `credalComp`, and non-commutativity of credal tensor. -/
abbrev Shadow2 : Prop :=
  (∀ {I J X Y Z K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
      [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (F : X → I → Y → K) (G : Y → J → Z → K) (u : Z → K),
      ((∀ x i y, 0 ≤ F x i y) →
        lowerPullback (credalComp F G) u = lowerPullback F (lowerPullback G u)) ∧
      (∀ i j x, lowerPullback (credalComp F G) u x ≤
        pullbackD (garble (fun x => F x i) fun y => G y j) u x)) ∧
  ((∀ j, pullbackD (garble (fun x => coinKernel x ()) fun y => keepOrFlip y j) payOne () = 1/2) ∧
    lowerPullback (credalComp coinKernel keepOrFlip) payOne () = 0) ∧
  (lowerExpectation (credalTensorLeft coinSet pointSet) agree = 0 ∧
    lowerExpectation (credalTensorRight coinSet pointSet) agree = 1/2)

/-- `SmoothAmbiguityMap` satisfies lower/mixture sandwich bounds, monotonicity, translation equivariance, constant preservation, and concavity. -/
abbrev Shadow3 : Prop :=
  ∀ {Θ I : Type} [Fintype Θ] [Nonempty Θ] [Fintype I] [Nonempty I]
    (η : ℝ) (μ : I → ℝ) (P : I → Θ → ℝ) (x y : Θ → ℝ) (c t : ℝ),
    0 < η → NonnegPrior μ → NormalisedPrior μ →
    (∀ i, NonnegPrior (P i)) → (∀ i, NormalisedPrior (P i)) →
    lowerExpectation P x ≤ expSmoothAmbiguity η μ P x ∧
    expSmoothAmbiguity η μ P x ≤ ∑ θ, mixture μ P θ * x θ ∧
    ((∀ θ, x θ ≤ y θ) → expSmoothAmbiguity η μ P x ≤ expSmoothAmbiguity η μ P y) ∧
    expSmoothAmbiguity η μ P (fun θ => x θ + c) = expSmoothAmbiguity η μ P x + c ∧
    expSmoothAmbiguity η μ P (fun _ => c) = c ∧
    (0 ≤ t → t ≤ 1 →
      (1 - t) * expSmoothAmbiguity η μ P x + t * expSmoothAmbiguity η μ P y ≤
        expSmoothAmbiguity η μ P (fun θ => (1 - t) * x θ + t * y θ))

/-- `SmoothAmbiguityMap` depends on generator list (not just hull) and fails the credal-monad algebra law, plus stochastic-dominance rule selection laws. -/
abbrev Shadow4 : Prop :=
  (lowerExpectation twoPointGens zeroTwoGamble = lowerExpectation threePointGens zeroTwoGamble ∧
    expSmoothAmbiguity 1 (fun _ : Fin 2 => (1 : ℝ) / 2) twoPointGens zeroTwoGamble <
      expSmoothAmbiguity 1 (fun _ : Fin 3 => (1 : ℝ) / 3) threePointGens zeroTwoGamble) ∧
  (expSmoothAmbiguity 1 (fun _ : Unit => (1 : ℝ)) (smoothStageOne ())
      (fun y => expSmoothAmbiguity 1 (fun _ : Fin 2 => (1 : ℝ) / 2) (smoothStageTwo y)
        zeroTwoGamble) <
    expSmoothAmbiguity 1 (fun _ : Unit × (Fin 2 → Fin 2) => (1 : ℝ) / 4)
      (credalComp smoothStageOne smoothStageTwo ()) zeroTwoGamble) ∧
  (∀ {A Θ K : Type} [Fintype A] [Nonempty A] [Fintype Θ]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K),
      (∃ a, IsFSDUndominated u p a) ∧
      (∃ a, IsSSDUndominated u p a) ∧
      (NormalisedPrior p → ∀ a, IsSSDUndominated u p a → IsFSDUndominated u p a))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Finite/CredalKernel.lean` and `Finite/SmoothAmbiguity.lean`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ⟨?_, credal_composition_loose, credal_tensor_not_commutative⟩, ?_,
    ⟨smoothAmbiguityMap_depends_on_generators, smoothAmbiguityMap_credalComp_ne_nested, ?_⟩⟩
  · intro Θ I K _ _ _ _ _ _ _ P x y s t c
    exact ⟨fun _ hw hw1 => lowerExpectation_le_mixture P x hw hw1,
      exists_generator_eq_lowerExpectation P x,
      lowerExpectation_superadditive P x y,
      fun hs => lowerExpectation_smul P x hs,
      fun ht0 ht1 => lowerExpectation_concave P x y ht0 ht1,
      fun hP hxy => lowerExpectation_mono hP hxy,
      fun hP => lowerExpectation_add_const hP x c,
      fun _ _ hk => prune_redundant_lowerExpectation hk x⟩
  · intro I J X Y Z K _ _ _ _ _ _ _ _ _ _ _ F G u
    exact ⟨fun hF => lowerPullback_credalComp hF G u,
      fun i j x => lowerPullback_credalComp_le F G u i j x⟩
  · intro Θ I _ _ _ _ η μ P x y c t hη hμ hμ1 hPn hP1
    have hb := smoothAmbiguityMap_bounds hη hμ hμ1 P x
    exact ⟨hb.1, hb.2,
      fun hxy => smoothAmbiguityMap_mono hη hμ hμ1 hPn hxy,
      smoothAmbiguityMap_add_const hη.ne' hμ hμ1 hP1 x c,
      smoothAmbiguityMap_const hη.ne' hμ1 hP1 c,
      fun ht0 ht1 => smoothAmbiguityMap_concave hη hμ hμ1 P x y ht0 ht1⟩
  · intro A Θ K _ _ _ _ _ _ u p
    exact ⟨stochasticDominance_order1_nonempty u p,
      stochasticDominance_order2_nonempty u p,
      fun hp1 _ h => stochasticDominance_order2_subset_order1 hp1 h⟩

end CategoricalDecisionAnalysisProofs.Shadows.CredalAndSmoothAmbiguity
