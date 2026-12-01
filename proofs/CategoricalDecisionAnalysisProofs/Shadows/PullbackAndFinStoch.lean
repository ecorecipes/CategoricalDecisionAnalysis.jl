import CategoricalDecisionAnalysisProofs.Finite.Pullback
import CategoricalDecisionAnalysisProofs.Theory.FinStoch

/-!
# SA-PASS shadow module: Value pullback, uncertainty algebras, and `FinStoch` effect functor

Claim `cda.pullback-finstoch`, from `Finite/Pullback.lean` and `Theory/FinStoch.lean`.
Decomposes C2 into four atomic shadows: generic `UncertaintyAlgebra` contravariant functor laws,
stochastic kernel pullback and pushforward duality (`D`), set-valued min/max pullback and lax
support bound (`P⁺`), and the contravariant monoidal effect functor on `FinStoch`.
-/

set_option autoImplicit false

namespace CategoricalDecisionAnalysisProofs.Shadows.PullbackAndFinStoch

open CategoryTheory MonoidalCategory DecisionAnalysisProofs FiniteKernelsProofs
  CategoricalDecisionAnalysisProofs

abbrev Candidate : Prop :=
  (∀ {T : Type → Type} {R : Type} [LE R] (E : UncertaintyAlgebra T R)
      {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype Z] [DecidableEq Z]
      (f : X → T Y) (g : Y → T Z) (u : X → R) (v w : Y → R) (z : Z → R),
      E.pullback E.pure u = u ∧
      E.pullback (E.kleisli f g) z = E.pullback f (E.pullback g z) ∧
      ((∀ x, E.MonotoneAt (f x)) → (∀ y, v y ≤ w y) → ∀ x, E.pullback f v x ≤ E.pullback f w x)) ∧
  (∀ {A X Y Z K : Type} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (f : X → Y → K) (g : Y → Z → K) (p : X → K) (u : A → Y → K) (v w : Y → K) (z : Z → K)
      (ux : X → K) (c : K),
      pullbackD (deterministic id) ux = ux ∧
      pullbackD (garble f g) z = pullbackD f (pullbackD g z) ∧
      (NonnegKernel f → (∀ y, v y ≤ w y) → ∀ x, pullbackD f v x ≤ pullbackD f w x) ∧
      (NormalisedKernel f → pullbackD f (fun _ => c) = fun _ => c) ∧
      (∀ a, expectedUtility u (push p f) a = expectedUtility (fun a => pullbackD f (u a)) p a) ∧
      push p (garble f g) = push (push p f) g) ∧
  (∀ {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (f : X → Finset Y) (hf : ∀ x, (f x).Nonempty)
      (g : Y → Finset Z) (hg : ∀ y, (g y).Nonempty)
      (ux : X → K) (uy : Y → K) (uz : Z → K) (k : X → Y → K),
      pullbackMin (fun x : X => ({x} : Finset X)) (fun x => Finset.singleton_nonempty x) ux = ux ∧
      pullbackMin (relComp f g) (relComp_nonempty hf hg) uz =
        pullbackMin f hf (pullbackMin g hg uz) ∧
      pullbackMax (fun x : X => ({x} : Finset X)) (fun x => Finset.singleton_nonempty x) ux = ux ∧
      pullbackMax (relComp f g) (relComp_nonempty hf hg) uz =
        pullbackMax f hf (pullbackMax g hg uz) ∧
      (StochasticKernel k → (∀ x y, k x y ≠ 0 → y ∈ f x) →
        ∀ x, pullbackMin f hf uy x ≤ pullbackD k uy x)) ∧
  (∀ {X Y Z W : FinStoch} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
      (uX : Effect X) (uY vY : Effect Y) (uZ : Effect Z) (uW : Effect W) (c : ℝ),
      effectPullback (𝟙 X) uX = uX ∧
      effectPullback (f ≫ g) uZ = effectPullback f (effectPullback g uZ) ∧
      effectPullback f (fun _ => c) = (fun _ => c) ∧
      ((∀ y, uY y ≤ vY y) → ∀ x, effectPullback f uY x ≤ effectPullback f vY x) ∧
      effectPullback (f ⊗ₘ h) (fun t : Y.carrier × W.carrier => uY t.1 * uW t.2) =
        (fun s : X.carrier × Z.carrier => effectPullback f uY s.1 * effectPullback h uW s.2) ∧
      effectFunctor.map f.op uY = effectPullback f uY)

/-- Generic `UncertaintyAlgebra` value pullback satisfies identity, contravariant Kleisli composition, and monotonicity. -/
abbrev Shadow1 : Prop :=
  ∀ {T : Type → Type} {R : Type} [LE R] (E : UncertaintyAlgebra T R)
    {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]
    (f : X → T Y) (g : Y → T Z) (u : X → R) (v w : Y → R) (z : Z → R),
    E.pullback E.pure u = u ∧
    E.pullback (E.kleisli f g) z = E.pullback f (E.pullback g z) ∧
    ((∀ x, E.MonotoneAt (f x)) → (∀ y, v y ≤ w y) → ∀ x, E.pullback f v x ≤ E.pullback f w x)

/-- Kernel pullback `pullbackD` satisfies identity, garbling functoriality, monotonicity, constant preservation, and pushforward duality. -/
abbrev Shadow2 : Prop :=
  ∀ {A X Y Z K : Type} [Fintype A] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : X → Y → K) (g : Y → Z → K) (p : X → K) (u : A → Y → K) (v w : Y → K) (z : Z → K)
    (ux : X → K) (c : K),
    pullbackD (deterministic id) ux = ux ∧
    pullbackD (garble f g) z = pullbackD f (pullbackD g z) ∧
    (NonnegKernel f → (∀ y, v y ≤ w y) → ∀ x, pullbackD f v x ≤ pullbackD f w x) ∧
    (NormalisedKernel f → pullbackD f (fun _ => c) = fun _ => c) ∧
    (∀ a, expectedUtility u (push p f) a = expectedUtility (fun a => pullbackD f (u a)) p a) ∧
    push p (garble f g) = push (push p f) g

/-- Multivalued `P⁺` min/max pullbacks are functorial under relational composition, and support-containing worst case lower-bounds expectation. -/
abbrev Shadow3 : Prop :=
  ∀ {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : X → Finset Y) (hf : ∀ x, (f x).Nonempty)
    (g : Y → Finset Z) (hg : ∀ y, (g y).Nonempty)
    (ux : X → K) (uy : Y → K) (uz : Z → K) (k : X → Y → K),
    pullbackMin (fun x : X => ({x} : Finset X)) (fun x => Finset.singleton_nonempty x) ux = ux ∧
    pullbackMin (relComp f g) (relComp_nonempty hf hg) uz =
      pullbackMin f hf (pullbackMin g hg uz) ∧
    pullbackMax (fun x : X => ({x} : Finset X)) (fun x => Finset.singleton_nonempty x) ux = ux ∧
    pullbackMax (relComp f g) (relComp_nonempty hf hg) uz =
      pullbackMax f hf (pullbackMax g hg uz) ∧
    (StochasticKernel k → (∀ x y, k x y ≠ 0 → y ∈ f x) →
      ∀ x, pullbackMin f hf uy x ≤ pullbackD k uy x)

/-- On the Markov category `FinStoch`, `effectFunctor : FinStochᵒᵖ ⥤ Type` acts by `effectPullback` and respects monoidal product effects. -/
abbrev Shadow4 : Prop :=
  ∀ {X Y Z W : FinStoch} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (uX : Effect X) (uY vY : Effect Y) (uZ : Effect Z) (uW : Effect W) (c : ℝ),
    effectPullback (𝟙 X) uX = uX ∧
    effectPullback (f ≫ g) uZ = effectPullback f (effectPullback g uZ) ∧
    effectPullback f (fun _ => c) = (fun _ => c) ∧
    ((∀ y, uY y ≤ vY y) → ∀ x, effectPullback f uY x ≤ effectPullback f vY x) ∧
    effectPullback (f ⊗ₘ h) (fun t : Y.carrier × W.carrier => uY t.1 * uW t.2) =
      (fun s : X.carrier × Z.carrier => effectPullback f uY s.1 * effectPullback h uW s.2) ∧
    effectFunctor.map f.op uY = effectPullback f uY

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Finite/Pullback.lean` and `Theory/FinStoch.lean`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T R _ E X Y Z _ _ _ _ _ _ f g u v w z
    exact ⟨E.pullback_pure u, E.pullback_kleisli f g z,
      fun hf hvw x => E.pullback_mono hf hvw x⟩
  · intro A X Y Z K _ _ _ _ _ _ _ _ f g p u v w z ux c
    exact ⟨pullbackD_identity ux, pullbackD_garble f g z,
      fun hf hvw x => pullbackD_mono hf hvw x,
      fun hf => pullbackD_const hf c,
      fun a => expectedUtility_push u p f a,
      push_garble p f g⟩
  · intro X Y Z K _ _ _ _ _ _ _ f hf g hg ux uy uz k
    exact ⟨pullbackMin_identity ux, pullbackMin_relComp f hf g hg uz,
      pullbackMax_identity ux, pullbackMax_relComp f hf g hg uz,
      fun hk hsupp x => pullbackMin_le_pullbackD hk f hf hsupp uy x⟩
  · intro X Y Z W f g h uX uY vY uZ uW c
    exact ⟨effectPullback_id uX, effectPullback_comp f g uZ,
      effectPullback_const f c, fun huv x => effectPullback_mono f huv x,
      effectPullback_tensor f h uY uW, effectFunctor_map f uY⟩

end CategoricalDecisionAnalysisProofs.Shadows.PullbackAndFinStoch
