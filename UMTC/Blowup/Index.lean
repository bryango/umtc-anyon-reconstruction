module

public import UMTC.Surgery.Signature
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Signature of an isolated framed component

An extra positive square raises the positive index by one, while
an extra nonpositive square leaves that index unchanged. The argument
allows arbitrary degeneracy of the original linking form.
-/

public section

noncomputable section

open Module LinearMap

namespace UMTC.Blowup

variable {A B : Type} [Fintype A] [Fintype B]

private theorem maximum (q : (A → ℝ) → ℝ) :
    IsGreatest {n | ∃ W : Submodule ℝ (A → ℝ), finrank ℝ W = n ∧
      ∀ x ∈ W, True ∧ (x ≠ 0 → 0 < q x)} (Linking.index (fun _ => True) q) := by
  have hb : BddAbove {n | ∃ W : Submodule ℝ (A → ℝ), finrank ℝ W = n ∧
      ∀ x ∈ W, True ∧ (x ≠ 0 → 0 < q x)} := by
    refine ⟨finrank ℝ (A → ℝ), ?_⟩
    rintro n ⟨W, rfl, _⟩
    exact W.finrank_le
  exact ⟨Nat.sSup_mem ⟨0, ⊥, by simp, by simp⟩ hb, fun _ hx => le_csSup hb hx⟩

/-- Positivity on nonzero vectors makes the parameterization injective. -/
private theorem bound {V : Type} [AddCommGroup V] [Module ℝ V]
    {q : (A → ℝ) → ℝ} (hq : q 0 = 0) (F : V →ₗ[ℝ] (A → ℝ))
    (h : ∀ x, x ≠ 0 → 0 < q (F x)) :
    finrank ℝ V ≤ Linking.index (fun _ => True) q := by
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have hp := h x hn
    rw [hx, hq] at hp
    exact (lt_irrefl _ hp)
  apply (maximum q).2
  refine ⟨F.range, finrank_range_of_inj hi, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨trivial, fun hx => h x (fun he => hx (by rw [he, map_zero]))⟩

variable (d : (B → ℝ) ≃ₗ[ℝ] (A → ℝ) × ℝ) (f : (A → ℝ) → ℝ) (g : (B → ℝ) → ℝ)

/-- A positive subspace meets the old slice in codimension at most one. -/
private theorem positive (hf : f 0 = 0) {p : ℝ} (hpos : 0 < p)
    (h : ∀ x, g x = f (d x).1 + p * (d x).2 ^ 2) :
    Linking.index (fun _ => True) g = Linking.index (fun _ => True) f + 1 := by
  apply le_antisymm
  · obtain ⟨V, hV, hv⟩ := (maximum g).1
    let F := d.toLinearMap.comp V.subtype
    let t := (LinearMap.snd ℝ (A → ℝ) ℝ).comp F
    have hs : finrank ℝ t.ker ≤ Linking.index (fun _ => True) f := by
      refine bound (V := ↥t.ker) hf ((LinearMap.fst ℝ (A → ℝ) ℝ).comp (F.comp t.ker.subtype)) ?_
      intro x hx
      have hn : x.val.val ≠ 0 := fun he => hx (Subtype.ext (Subtype.ext he))
      have ht : (d x.val.val).2 = 0 := x.property
      have hp := (hv _ x.val.property).2 hn
      rw [h, ht, sq, zero_mul, mul_zero, add_zero] at hp
      exact hp
    have hr := t.range.finrank_le
    rw [finrank_self] at hr
    have ht := t.finrank_range_add_finrank_ker
    omega
  · obtain ⟨W, hW, hw⟩ := (maximum f).1
    have hg : g 0 = 0 := by simp [h, hf]
    rw [← hW, ← finrank_self ℝ, ← finrank_prod]
    apply bound hg (d.symm.toLinearMap.comp
      (W.subtype.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
    rintro ⟨x,t⟩ hn
    change 0 < g (d.symm (x.val, t))
    rw [h, d.apply_symm_apply]
    by_cases hx : x.val = 0
    · have ht : t ≠ 0 := fun he => hn (Prod.ext (Subtype.ext hx) he)
      change 0 < f x.val + p * t ^ 2
      rw [hx, hf, zero_add]
      exact mul_pos hpos (sq_pos_of_ne_zero ht)
    · exact add_pos_of_pos_of_nonneg ((hw _ x.property).2 hx) (mul_nonneg hpos.le (sq_nonneg _))

/-- For a nonpositive square the projection of every positive subspace is positive. -/
private theorem nonpositive (hf : f 0 = 0) {p : ℝ} (hle : p ≤ 0)
    (h : ∀ x, g x = f (d x).1 + p * (d x).2 ^ 2) :
    Linking.index (fun _ => True) g = Linking.index (fun _ => True) f := by
  apply le_antisymm
  · obtain ⟨V, hV, hv⟩ := (maximum g).1
    rw [← hV]
    apply bound hf ((LinearMap.fst ℝ (A → ℝ) ℝ).comp (d.toLinearMap.comp V.subtype))
    intro x hx
    have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
    have hp := (hv _ x.property).2 hn
    rw [h] at hp
    exact lt_of_lt_of_le hp (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)))
  · obtain ⟨W, hW, hw⟩ := (maximum f).1
    have hg : g 0 = 0 := by simp [h, hf]
    rw [← hW]
    apply bound hg (d.symm.toLinearMap.comp (W.subtype.prod 0))
    intro x hx
    change 0 < g (d.symm (x.val, 0))
    rw [h, d.apply_symm_apply]
    change 0 < f x.val + p * (0 : ℝ)^2
    rw [sq, zero_mul, mul_zero, add_zero]
    exact (hw _ x.property).2 (fun he => hx (Subtype.ext he))

private def split (e : B ≃ A ⊕ Unit) : (B → ℝ) ≃ₗ[ℝ] (A → ℝ) × ℝ where
  toFun x := (fun i => x (e.symm (.inl i)), x (e.symm (.inr ())))
  invFun y b := Sum.elim y.1 (fun _ => y.2) (e b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext b
    obtain ⟨a, rfl⟩ := e.symm.surjective b
    cases a <;> simp
  right_inv y := by
    apply Prod.ext
    · funext a
      simp
    · simp

/-- A diagonal summand of size one contributes the sign of its entry,
including the degenerate case. -/
theorem signature_block_general (e : B ≃ A ⊕ Unit)
    (f : (A → ℝ) → ℝ) (g : (B → ℝ) → ℝ) (p : ℤ) (hf : f 0 = 0)
    (h : ∀ x, g x = f (fun i => x (e.symm (.inl i))) + (p : ℝ) * (x (e.symm (.inr ()))) ^ 2) :
    Linking.signature (fun _ => True) g = Linking.signature (fun _ => True) f + p.sign := by
  let d := split e
  change ∀ x, g x = f (d x).1 + (p : ℝ) * (d x).2 ^ 2 at h
  have hn : -f 0 = 0 := by rw [hf, neg_zero]
  have hm (x) : -g x = -f (d x).1 + (-(p : ℝ)) * (d x).2 ^ 2 := by rw [h]; ring
  unfold Linking.signature
  rcases lt_trichotomy 0 p with hp|hp|hp
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hp
    rw [positive d f g hf hpos h,
      nonpositive d (fun x => -f x) (fun x => -g x) hn (neg_nonpos.mpr hpos.le) hm,
      Int.sign_eq_one_of_pos hp]
    omega
  · subst p
    rw [nonpositive d f g hf (by simp : (↑(0 : ℤ) : ℝ) ≤ 0) h,
      nonpositive d (fun x => -f x) (fun x => -g x) hn (by simp : -(↑(0 : ℤ) : ℝ) ≤ 0) hm,
      Int.sign_zero, add_zero]
  · have hneg : (p : ℝ) < 0 := by exact_mod_cast hp
    rw [nonpositive d f g hf hneg.le h,
      positive d (fun x => -f x) (fun x => -g x) hn (neg_pos.mpr hneg) hm,
      Int.sign_eq_neg_one_of_neg hp]
    omega

/-- An isolated unknot of framing +1 or −1 changes the signature by that framing. -/
theorem signature_block (e : B ≃ A ⊕ Unit)
    (f : (A → ℝ) → ℝ) (g : (B → ℝ) → ℝ) (p : ℤ)
    (hf : f 0 = 0) (hp : p = 1 ∨ p = -1)
    (h : ∀ x, g x = f (fun i => x (e.symm (.inl i))) + (p : ℝ) * (x (e.symm (.inr ()))) ^ 2) :
    Linking.signature (fun _ => True) g = Linking.signature (fun _ => True) f + p := by
  rw [signature_block_general e f g p hf h]
  rcases hp with rfl | rfl <;> rfl

end UMTC.Blowup
