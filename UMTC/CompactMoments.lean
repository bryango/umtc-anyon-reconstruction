module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compact moment matching

On a compact space with a measure of full support,
the joint moments of a family of continuous observables closed under complex conjugation
determine its joint image.
The index set of observables can be infinite.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace UMTC

section

variable {X Y T : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y]

omit [CompactSpace Y] in
private lemma integrable_compact_pullback (μ : Measure X) [IsFiniteMeasure μ]
    (F : C(X, Y)) (φ : C(Y, ℂ)) : Integrable (fun x => φ (F x)) μ :=
  (φ.continuous.comp F.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_compact_pullback_integral (μ : Measure X) [IsFiniteMeasure μ]
    (F : C(X, Y)) : Continuous (fun φ : C(Y, ℂ) => ∫ x, φ (F x) ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨μ.real univ, measureReal_nonneg⟩) ?_).continuous
  intro φ ψ
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (integrable_compact_pullback μ F φ)
    (integrable_compact_pullback μ F ψ), mul_comm]
  exact norm_integral_le_of_norm_le_const
    (.of_forall fun x => (φ - ψ).norm_coe_le_norm (F x))

omit [CompactSpace Y] in
private lemma moment_monomial (z : T → C(Y, ℂ))
    (hstar : ∀ t, ∃ u, z u = star (z t)) (φ : C(Y, ℂ))
    (hφ : φ ∈ Submonoid.closure (range z ∪ star (range z))) :
    ∃ l : List T, ∀ y, φ y = (l.map fun t => z t y).prod := by
  induction hφ using Submonoid.closure_induction with
  | mem φ h =>
    have hmem : φ ∈ range z := by
      rcases h with h | h
      · exact h
      · obtain ⟨t, ht⟩ := Set.mem_star.mp h
        obtain ⟨u, hu⟩ := hstar t
        exact ⟨u, by rw [hu, ht, star_star]⟩
    obtain ⟨t, rfl⟩ := hmem
    exact ⟨[t], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul φ ψ _ _ hφ hψ =>
    obtain ⟨l, hl⟩ := hφ
    obtain ⟨k, hk⟩ := hψ
    exact ⟨l ++ k, by simp only [mul_apply, hl, hk, List.map_append,
      List.prod_append, implies_true]⟩

/-- Stone–Weierstrass extends the moment identities to continuous test functions. -/
private lemma compact_moment_integral (μ : Measure X) [IsFiniteMeasure μ]
    (F G : C(X, Y)) (z : T → C(Y, ℂ))
    (hstar : ∀ t, ∃ u, z u = star (z t))
    (hsep : ∀ y y' : Y, y ≠ y' → ∃ t, z t y ≠ z t y')
    (mom : ∀ l : List T, (∫ x, (l.map fun t => z t (F x)).prod ∂μ) =
      ∫ x, (l.map fun t => z t (G x)).prod ∂μ) (φ : C(Y, ℂ)) :
    (∫ x, φ (F x) ∂μ) = ∫ x, φ (G x) ∂μ := by
  let A := StarAlgebra.adjoin ℂ (range z)
  have hsepA : A.SeparatesPoints := by
    intro y y' h
    obtain ⟨t, ht⟩ := hsep y y' h
    exact ⟨_, ⟨z t, StarAlgebra.mem_adjoin_of_mem ℂ (mem_range_self t), rfl⟩, ht⟩
  have hφ : φ ∈ closure (A : Set C(Y, ℂ)) := by
    change φ ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsepA]
    trivial
  refine closure_minimal ?_ (isClosed_eq (continuous_compact_pullback_integral μ F)
    (continuous_compact_pullback_integral μ G)) hφ
  intro ψ hψ
  change ψ ∈ (StarAlgebra.adjoin ℂ (range z)).toSubalgebra.toSubmodule at hψ
  rw [StarAlgebra.adjoin_eq_span] at hψ
  change (∫ x, ψ (F x) ∂μ) = ∫ x, ψ (G x) ∂μ
  induction hψ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨l, hl⟩ := moment_monomial z hstar ψ h
    simp only [hl, mom]
  | zero => simp
  | add ψ χ _ _ hψ hχ =>
    simp only [add_apply]
    rw [integral_add (integrable_compact_pullback μ F ψ) (integrable_compact_pullback μ F χ),
      integral_add (integrable_compact_pullback μ G ψ) (integrable_compact_pullback μ G χ), hψ, hχ]
  | smul c ψ _ hψ => simp only [smul_apply, integral_smul, hψ]

end

/-- A family of continuous observables and their conjugates on a compact space
with full support is determined up to equality of joint images by all its moments. -/
theorem compact_moment_match {X T : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (f g : X → T → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hstar : ∀ t, ∃ u, (∀ x, f x u = star (f x t)) ∧ (∀ x, g x u = star (g x t)))
    (mom : ∀ l : List T, (∫ x, (l.map (f x)).prod ∂μ) = ∫ x, (l.map (g x)).prod ∂μ)
    (x : X) : ∃ y, ∀ t, f x t = g y t := by
  let K := range f ∪ range g
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_range hf).union (isCompact_range hg))
  let F : C(X, K) := ⟨_, hf.subtype_mk fun y => Or.inl (mem_range_self y)⟩
  let G : C(X, K) := ⟨_, hg.subtype_mk fun y => Or.inr (mem_range_self y)⟩
  let z : T → C(K, ℂ) := fun t =>
    ⟨fun y => y.val t, (continuous_apply t).comp continuous_subtypeVal⟩
  have hs : ∀ t, ∃ u, z u = star (z t) := by
    intro t
    obtain ⟨u, hu, hu'⟩ := hstar t
    refine ⟨u, ?_⟩
    ext ⟨y, hy⟩ : 1
    rcases hy with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact hu w
    · exact hu' w
  have hsep : ∀ y y' : K, y ≠ y' → ∃ t, z t y ≠ z t y' := by
    intro y y' h
    by_contra! he
    exact h (Subtype.ext (funext he))
  suffices F x ∈ range G by
    obtain ⟨y, hy⟩ := this
    exact ⟨y, fun t => congrArg (fun v : K => v.val t) hy.symm⟩
  by_contra h
  obtain ⟨φ, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_range G.continuous).isClosed isClosed_singleton (disjoint_singleton_right.mpr h)
  let ψ : C(K, ℂ) := ⟨fun y => φ y, Complex.continuous_ofReal.comp φ.continuous⟩
  have htest := compact_moment_integral μ F G z hs hsep mom ψ
  have hp : 0 < ∫ y, φ (F y) ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (φ.continuous.comp F.continuous)
      ((φ.continuous.comp F.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun y => (hb (F y)).1) (show φ (F x) ≠ 0 from (hone (mem_singleton _)).trans_ne one_ne_zero)
  have hzero' (y : X) : φ (G y) = 0 := hzero (mem_range_self y)
  change (∫ y, (φ (F y) : ℂ) ∂μ) = ∫ y, (φ (G y) : ℂ) ∂μ at htest
  simp only [hzero', Complex.ofReal_zero, integral_zero, integral_complex_ofReal,
    Complex.ofReal_eq_zero] at htest
  exact hp.ne' htest

end UMTC
