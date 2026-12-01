import CategoricalDecisionAnalysisProofs.Finite.Sequential
import CategoricalDecisionAnalysisProofs.Finite.MultiStageFlat
import CategoricalDecisionAnalysisProofs.Finite.TransportedAlgebra

/-!
# SA-PASS shadow module: Selection products, arbitrary-horizon backward induction, and CARA transport

Claim `cda.sequential-multistage-cara`, from `Finite/Sequential.lean`, `Finite/MultiStageFlat.lean`,
and `Finite/TransportedAlgebra.lean`.
Decomposes C7a, C7b, arbitrary-horizon flat equivalence, and C4 certainty-equivalent transport
into four atomic shadows: Escardó–Oliva selection products, two-stage flat optimality, arbitrary-
horizon flat optimality, and transported algebras with CARA exact backward induction.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.SequentialMultiStageAndCARA

open Finset DecisionAnalysisProofs CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {A B K : Type} [Fintype A] [Nonempty A] [LinearOrder A]
      [Fintype B] [Nonempty B] [LinearOrder B] [LinearOrder K]
      (p : A × B → K) (u : A → B → K),
      (∀ (ε : (A → K) → A) (δ : A → (B → K) → B),
        quantifier (selProd ε δ) p = quantifier ε (fun a => quantifier (δ a) (fun b => p (a, b))) ∧
        (IsArgmax ε → (∀ a, IsArgmax (δ a)) → IsArgmax (selProd ε δ))) ∧
      p (selProd firstArgmax (fun _ => firstArgmax) p) = maxOver p ∧
      quantifier (selProd firstArgmax fun _ => firstArgmin) (fun x : A × B => u x.1 x.2) =
        maxOver (worstCase u)) ∧
  (∀ {T : Type → Type} {K A₁ X₁ A₂ X₂ : Type}
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [Fintype A₁] [Nonempty A₁] [Fintype X₁] [DecidableEq X₁]
      [Fintype A₂] [Nonempty A₂] [Fintype X₂] [DecidableEq X₂]
      (E : UncertaintyAlgebra T K) (P : TwoStage T K A₁ X₁ A₂ X₂),
      (∀ a₁, E.MonotoneAt (P.step₁ a₁)) → (∀ x₁ a₂, E.AdditiveAt (P.step₂ x₁ a₂)) →
      (∀ a₁ π, P.flatValue E a₁ π = P.nestedValue E a₁ π) ∧
      (∀ a₁ π, P.IsBackwardPolicy E a₁ π →
        P.backwardValue E = P.flatValue E a₁ π ∧
        ∀ a₁' π', P.flatValue E a₁' π' ≤ P.flatValue E a₁ π) ∧
      (∃ a₁ π, P.IsBackwardPolicy E a₁ π)) ∧
  (∀ {T : Type → Type} {S A K : Type}
      [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [LinearOrder A]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (E : UncertaintyAlgebra T K) (step : S → A → T S) (r : S → A → S → K)
      (n : ℕ) (πs : PolicySeq S A n) (s : S),
      (∀ s a, E.MonotoneAt (step s a)) → (∀ s a, E.AdditiveAt (step s a)) →
      horizonFlatValue E step r πs s = horizonPolicyValue E.expect step r (PolicySeq.toList πs) s ∧
      horizonFlatValue E step r πs s ≤ horizonBackwardValue E.expect step r n s ∧
      horizonFlatValue E step r πs s ≤
        horizonFlatValue E step r (horizonBackwardPolicySeq E step r n) s) ∧
  ((∀ {T : Type → Type} {R S X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        [Preorder R] [Preorder S]
        (E : UncertaintyAlgebra T S) (u : R ≃ S) (f : X → T Y) (g : Y → R) (x : X),
        (transportedAlgebra E u).pullback f g x = u.symm (E.pullback f (fun y => u (g y)) x) ∧
        (Monotone u → Monotone u.symm → ∀ m : T X, E.MonotoneAt m →
          (transportedAlgebra E u).MonotoneAt m)) ∧
   (∀ {X Y A₁ X₁ A₂ X₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        [Fintype A₁] [Nonempty A₁] [Fintype X₁] [Nonempty X₁] [DecidableEq X₁]
        [Fintype A₂] [Nonempty A₂] [Fintype X₂] [Nonempty X₂] [DecidableEq X₂]
        (r : ℝ) (f : X → ℝ) (x : X) (m : X → ℝ) (k : X → Y → ℝ) (g : Y → ℝ)
        (step₁ : A₁ → X₁ → ℝ) (reward₁ : A₁ → X₁ → ℝ)
        (step₂ : X₁ → A₂ → X₂ → ℝ) (reward₂ : X₁ → A₂ → X₂ → ℝ)
        (a₁ a₁' : A₁) (π π' : X₁ → A₂),
        0 < r →
        caraCE r (fun y => if y = x then (1 : ℝ) else 0) f = f x ∧
        (StochasticKernel k →
          caraCE r (fun y => ∑ x', m x' * k x' y) g = caraCE r m (fun x' => caraCE r (k x') g)) ∧
        ((∀ a, NonnegPrior (step₁ a) ∧ NormalisedPrior (step₁ a)) →
         (∀ x₁ a₂, NonnegPrior (step₂ x₁ a₂) ∧ NormalisedPrior (step₂ x₁ a₂)) →
          caraCE r (fun t : X₁ × X₂ => step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2)
            (fun t => reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2) =
          caraCE r (step₁ a₁)
            (fun x₁ => reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) ∧
          ((∀ x₁ a₂, caraCE r (step₂ x₁ a₂) (reward₂ x₁ a₂) ≤
              caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) →
           (∀ a, caraCE r (step₁ a)
              (fun x₁ => reward₁ a x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) ≤
            caraCE r (step₁ a₁)
              (fun x₁ => reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)))) →
            caraCE r (fun t : X₁ × X₂ => step₁ a₁' t.1 * step₂ t.1 (π' t.1) t.2)
              (fun t => reward₁ a₁' t.1 + reward₂ t.1 (π' t.1) t.2) ≤
            caraCE r (fun t : X₁ × X₂ => step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2)
              (fun t => reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2)))))

/-- C7a: Escardó–Oliva selection products multiply quantifiers, preserve argmax, attain joint maxima, and recover maximin. -/
abbrev Shadow1 : Prop :=
  ∀ {A B K : Type} [Fintype A] [Nonempty A] [LinearOrder A]
    [Fintype B] [Nonempty B] [LinearOrder B] [LinearOrder K]
    (p : A × B → K) (u : A → B → K),
    (∀ (ε : (A → K) → A) (δ : A → (B → K) → B),
      quantifier (selProd ε δ) p = quantifier ε (fun a => quantifier (δ a) (fun b => p (a, b))) ∧
      (IsArgmax ε → (∀ a, IsArgmax (δ a)) → IsArgmax (selProd ε δ))) ∧
    p (selProd firstArgmax (fun _ => firstArgmax) p) = maxOver p ∧
    quantifier (selProd firstArgmax fun _ => firstArgmin) (fun x : A × B => u x.1 x.2) =
      maxOver (worstCase u)

/-- C7b: For any monotone reward-additive `UncertaintyAlgebra`, two-stage flat value equals nested value and backward induction is flat-optimal. -/
abbrev Shadow2 : Prop :=
  ∀ {T : Type → Type} {K A₁ X₁ A₂ X₂ : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype A₁] [Nonempty A₁] [Fintype X₁] [DecidableEq X₁]
    [Fintype A₂] [Nonempty A₂] [Fintype X₂] [DecidableEq X₂]
    (E : UncertaintyAlgebra T K) (P : TwoStage T K A₁ X₁ A₂ X₂),
    (∀ a₁, E.MonotoneAt (P.step₁ a₁)) → (∀ x₁ a₂, E.AdditiveAt (P.step₂ x₁ a₂)) →
    (∀ a₁ π, P.flatValue E a₁ π = P.nestedValue E a₁ π) ∧
    (∀ a₁ π, P.IsBackwardPolicy E a₁ π →
      P.backwardValue E = P.flatValue E a₁ π ∧
      ∀ a₁' π', P.flatValue E a₁' π' ≤ P.flatValue E a₁ π) ∧
    (∃ a₁ π, P.IsBackwardPolicy E a₁ π)

/-- Arbitrary-horizon (`n : ℕ`) flat = nested equivalence and global flat optimality of the backward-induction policy sequence. -/
abbrev Shadow3 : Prop :=
  ∀ {T : Type → Type} {S A K : Type}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [LinearOrder A]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : UncertaintyAlgebra T K) (step : S → A → T S) (r : S → A → S → K)
    (n : ℕ) (πs : PolicySeq S A n) (s : S),
    (∀ s a, E.MonotoneAt (step s a)) → (∀ s a, E.AdditiveAt (step s a)) →
    horizonFlatValue E step r πs s = horizonPolicyValue E.expect step r (PolicySeq.toList πs) s ∧
    horizonFlatValue E step r πs s ≤ horizonBackwardValue E.expect step r n s ∧
    horizonFlatValue E step r πs s ≤
      horizonFlatValue E step r (horizonBackwardPolicySeq E step r n) s

/-- C4 certainty-equivalent transport and CARA Eilenberg–Moore laws (`caraCE_pure`, `caraCE_bind`, flat = nested, backward optimality). -/
abbrev Shadow4 : Prop :=
  (∀ {T : Type → Type} {R S X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Preorder R] [Preorder S]
      (E : UncertaintyAlgebra T S) (u : R ≃ S) (f : X → T Y) (g : Y → R) (x : X),
      (transportedAlgebra E u).pullback f g x = u.symm (E.pullback f (fun y => u (g y)) x) ∧
      (Monotone u → Monotone u.symm → ∀ m : T X, E.MonotoneAt m →
        (transportedAlgebra E u).MonotoneAt m)) ∧
  (∀ {X Y A₁ X₁ A₂ X₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype A₁] [Nonempty A₁] [Fintype X₁] [Nonempty X₁] [DecidableEq X₁]
      [Fintype A₂] [Nonempty A₂] [Fintype X₂] [Nonempty X₂] [DecidableEq X₂]
      (r : ℝ) (f : X → ℝ) (x : X) (m : X → ℝ) (k : X → Y → ℝ) (g : Y → ℝ)
      (step₁ : A₁ → X₁ → ℝ) (reward₁ : A₁ → X₁ → ℝ)
      (step₂ : X₁ → A₂ → X₂ → ℝ) (reward₂ : X₁ → A₂ → X₂ → ℝ)
      (a₁ a₁' : A₁) (π π' : X₁ → A₂),
      0 < r →
      caraCE r (fun y => if y = x then (1 : ℝ) else 0) f = f x ∧
      (StochasticKernel k →
        caraCE r (fun y => ∑ x', m x' * k x' y) g = caraCE r m (fun x' => caraCE r (k x') g)) ∧
      ((∀ a, NonnegPrior (step₁ a) ∧ NormalisedPrior (step₁ a)) →
       (∀ x₁ a₂, NonnegPrior (step₂ x₁ a₂) ∧ NormalisedPrior (step₂ x₁ a₂)) →
        caraCE r (fun t : X₁ × X₂ => step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2)
          (fun t => reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2) =
        caraCE r (step₁ a₁)
          (fun x₁ => reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) ∧
        ((∀ x₁ a₂, caraCE r (step₂ x₁ a₂) (reward₂ x₁ a₂) ≤
            caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) →
         (∀ a, caraCE r (step₁ a)
            (fun x₁ => reward₁ a x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁))) ≤
          caraCE r (step₁ a₁)
            (fun x₁ => reward₁ a₁ x₁ + caraCE r (step₂ x₁ (π x₁)) (reward₂ x₁ (π x₁)))) →
          caraCE r (fun t : X₁ × X₂ => step₁ a₁' t.1 * step₂ t.1 (π' t.1) t.2)
            (fun t => reward₁ a₁' t.1 + reward₂ t.1 (π' t.1) t.2) ≤
          caraCE r (fun t : X₁ × X₂ => step₁ a₁ t.1 * step₂ t.1 (π t.1) t.2)
            (fun t => reward₁ a₁ t.1 + reward₂ t.1 (π t.1) t.2))))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Sequential.lean`, `MultiStageFlat.lean`, and `TransportedAlgebra.lean`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro A B K _ _ _ _ _ _ _ p u
    exact ⟨fun ε δ => ⟨quantifier_selProd ε δ p, fun hε hδ => hε.product hδ⟩,
      selProd_firstArgmax_spec p, quantifier_selProd_maximin u⟩
  · intro T K A₁ X₁ A₂ X₂ _ _ _ _ _ _ _ _ _ _ _ E P hmono hadd
    exact ⟨fun a₁ π => P.flatValue_eq_nestedValue E hadd a₁ π,
      fun a₁ π h => ⟨P.backwardValue_eq_flatValue E hadd h,
        fun a₁' π' => h.flatValue_optimal E P hmono hadd a₁' π'⟩,
      P.exists_isBackwardPolicy E⟩
  · intro T S A K _ _ _ _ _ _ _ _ E step r n πs s hmono hadd
    exact ⟨horizonFlatValue_eq_nested E step r hadd πs s,
      horizonFlatValue_le_backwardValue E step r hmono hadd πs s,
      horizonFlatValue_backwardPolicy_optimal E step r hmono hadd πs s⟩
  · intro T R S X Y _ _ _ _ _ _ E u f g x
    exact ⟨transportedAlgebra_pullback E u f g x,
      fun hu hinv _ hm => transportedAlgebra_monotoneAt E u hu hinv hm⟩
  · intro X Y A₁ X₁ A₂ X₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r f x m k g
      step₁ reward₁ step₂ reward₂ a₁ a₁' π π' hr
    exact ⟨caraCE_pure hr f x,
      fun hk => caraCE_bind hr m hk g,
      fun h₁ h₂ =>
        ⟨cara_twoStage_flat_eq_nested hr step₁ reward₁ step₂ h₂ reward₂ a₁ π,
         fun hπ ha₁ => cara_twoStage_backward_optimal hr step₁ h₁ reward₁ step₂ h₂ reward₂
           hπ ha₁ a₁' π'⟩⟩

end CategoricalDecisionAnalysisProofs.Shadows.SequentialMultiStageAndCARA
