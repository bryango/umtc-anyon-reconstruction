module

public import UMTC.Surgery.Signature
public import UMTC.Calculus.Exterior
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# Elimination of zero-framed meridians

A zero-framed meridian contributes only mixed terms to the linking form.
Each independent constraint raises the positive and negative indices by one.
The remaining signature is the signature on the space of conserved weights.
-/

@[expose] public section

noncomputable section

namespace UMTC.Linking

open Module LinearMap
open scoped Classical

variable {A B : Type}

/-- Complete linking form before removing the meridian variables. -/
def withMeridians [Fintype B] (p : QuadraticForm ℝ (A → ℝ)) (L : (A → ℝ) →ₗ[ℝ] (B → ℝ))
    (t : ℝ) (z : A ⊕ B → ℝ) : ℝ :=
  p (z ∘ Sum.inl) + t * (L (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inr))

private theorem index_greatest [Fintype A] (adm : (A → ℝ) → Prop) (h : adm 0)
    (p : (A → ℝ) → ℝ) :
    IsGreatest {n | ∃ W : Submodule ℝ (A → ℝ), finrank ℝ W = n ∧
      ∀ x ∈ W, adm x ∧ (x ≠ 0 → 0 < p x)} (index adm p) := by
  unfold index
  have hb : BddAbove {n | ∃ W : Submodule ℝ (A → ℝ), finrank ℝ W = n ∧
      ∀ x ∈ W, adm x ∧ (x ≠ 0 → 0 < p x)} := by
    refine ⟨finrank ℝ (A → ℝ), ?_⟩
    rintro n ⟨W, rfl, _⟩
    exact W.finrank_le
  exact ⟨Nat.sSup_mem ⟨0, ⊥, by simp, by simp [h]⟩ hb, fun _ hx => le_csSup hb hx⟩

/-- Choose an inverse on the range, extended linearly to the whole codomain. -/
private theorem section_on_range (L : (A → ℝ) →ₗ[ℝ] (B → ℝ)) :
    ∃ r : (B → ℝ) →ₗ[ℝ] (A → ℝ), ∀ x, L (r (L x)) = L x := by
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨r, hr⟩ := s.exists_extend
  refine ⟨r, fun x => ?_⟩
  have h : r (L x) = s (L.rangeRestrict x) := LinearMap.congr_fun hr (L.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict x))

variable [Fintype B] (p : QuadraticForm ℝ (A → ℝ)) (L : (A → ℝ) →ₗ[ℝ] (B → ℝ))

/-- Polarization expresses the change of the quadratic part after projection
as a term linear in the meridian constraints. -/
private theorem shear (r : (B → ℝ) →ₗ[ℝ] (A → ℝ)) :
    ∃ G : (A → ℝ) →ₗ[ℝ] (B → ℝ), ∀ x, L x ⬝ᵥ G x = p x - p (x - r (L x)) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let P := LinearMap.id - r.comp L
  let b := QuadraticMap.associatedHom ℝ p
  let G : (A → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i =>
    (b (r (fun j => if i = j then 1 else 0))).comp (LinearMap.id + P)
  refine ⟨G, fun x => ?_⟩
  have he : L x ⬝ᵥ G x = b (r (L x)) (x + P x) := by
    let g := (b.flip (x + P x)).comp r
    simpa only [g, G, dotProduct, LinearMap.pi_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.comp_apply, LinearMap.flip_apply, smul_eq_mul]
      using (g.pi_apply_eq_sum_univ (L x)).symm
  rw [he]
  change b (r (L x)) (x + P x) = p x - p (P x)
  have hd : r (L x) = x - P x := by simp [P]
  rw [hd, map_sub, LinearMap.sub_apply, map_add, map_add]
  have hs : b (P x) x = b x (P x) := QuadraticMap.associated_isSymm ℝ p _ _
  have hb (z) : b z z = p z := p.associated_eq_self_apply ℝ _
  rw [hs, hb, hb]
  ring

variable [Fintype A]

/-- A positive subspace projects injectively to the main variables.
Its intersection with the constraints has codimension at most the rank of L. -/
private theorem index_upper (t : ℝ) :
    index (fun _ => True) (withMeridians p L t) ≤
      index (fun x => L x = 0) p + finrank ℝ L.range := by
  obtain ⟨V, hv, hp⟩ := (index_greatest (fun _ => True) trivial (withMeridians p L t)).1
  let π := (LinearMap.fst ℝ (A → ℝ) (B → ℝ)).comp
    (LinearEquiv.sumArrowLequivProdArrow A B ℝ ℝ).toLinearMap
  let f := π.comp V.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ he
    change z ∘ Sum.inl = 0 at he
    apply Subtype.ext
    change z = 0
    by_contra hn
    have h := (hp z hz).2 hn
    simp [withMeridians, he] at h
  have hker : finrank ℝ (f.range ⊓ L.ker : Submodule ℝ (A → ℝ)) ≤
      index (fun x => L x = 0) p := by
    apply (index_greatest (fun x => L x = 0) (map_zero L) p).2
    refine ⟨_, rfl, ?_⟩
    rintro _ ⟨⟨⟨z, hz⟩, rfl⟩, hk⟩
    change L (z ∘ Sum.inl) = 0 at hk
    refine ⟨hk, ?_⟩
    change z ∘ Sum.inl ≠ 0 → 0 < p (z ∘ Sum.inl)
    intro hx
    have hn : z ≠ 0 := fun he => hx (by rw [he]; rfl)
    simpa only [withMeridians, hk, zero_dotProduct, mul_zero, add_zero] using (hp z hz).2 hn
  have hd := Submodule.finrank_sup_add_finrank_inf_eq f.range L.ker
  have hs := (f.range ⊔ L.ker : Submodule ℝ (A → ℝ)).finrank_le
  have hl := L.finrank_range_add_finrank_ker
  have hf := LinearMap.finrank_range_of_inj hinj
  omega

/-- Lift the sum of a maximal positive subspace of the constraint kernel
and its complementary directions to the graph with value p(Px) + |Lx|². -/
private theorem index_lower {t : ℝ} (ht : t ≠ 0) :
    index (fun x => L x = 0) p + finrank ℝ L.range ≤
      index (fun _ => True) (withMeridians p L t) := by
  obtain ⟨r, hr⟩ := section_on_range L
  let P := LinearMap.id - r.comp L
  have hP (x) : P x = x - r (L x) := rfl
  have hfix (x) (hx : L x = 0) : P x = x := by simp [hP, hx]
  have hPK : P.range = L.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker, hP, map_sub, hr, sub_self]
    · intro hx
      exact ⟨x, hfix x hx⟩
  obtain ⟨W, hw, hW⟩ := (index_greatest (fun x => L x = 0) (map_zero L) p).1
  -- P projects onto the kernel of L, so its kernel supplies the extra directions.
  let V := W ⊔ P.ker
  have hdis : Disjoint W P.ker := by
    rw [Submodule.disjoint_def]
    intro x hx hk
    exact (hfix x (hW x hx).1).symm.trans hk
  have hdim : finrank ℝ V = index (fun x => L x = 0) p + finrank ℝ L.range := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W P.ker
    rw [hdis.eq_bot, finrank_bot, add_zero, hw] at hs
    have hp := P.finrank_range_add_finrank_ker
    rw [hPK] at hp
    have hl := L.finrank_range_add_finrank_ker
    unfold V
    omega
  have hVW (x) (hx : x ∈ V) : P x ∈ W := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hfix y (hW y hy).1, show P z = 0 from hz, add_zero]
    exact hy
  obtain ⟨G, hG⟩ := shear p L r
  let F := (LinearEquiv.sumArrowLequivProdArrow A B ℝ ℝ).symm.toLinearMap.comp
    (LinearMap.prod LinearMap.id (t⁻¹ • (L - G)))
  have hg (x) : withMeridians p L t (F x) = p (P x) + L x ⬝ᵥ L x := by
    change p x + t * (L x ⬝ᵥ (t⁻¹ • (L x - G x))) = _
    rw [dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ ht, dotProduct_sub, hG, hP]
    ring
  have hinj : Function.Injective (F.comp V.subtype) := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z => z ∘ Sum.inl) hxy)
  apply (index_greatest (fun _ => True) trivial (withMeridians p L t)).2
  refine ⟨(F.comp V.subtype).range, (finrank_range_of_inj hinj).trans hdim, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  refine ⟨trivial, ?_⟩
  change F x ≠ 0 → 0 < withMeridians p L t (F x)
  intro hn
  have hpos := (hW (P x) (hVW x hx)).2
  have hn' : x ≠ 0 := by rintro rfl; exact hn (map_zero F)
  have hsq : 0 ≤ L x ⬝ᵥ L x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [hg]
  by_cases hpx : P x = 0
  · have hlx : L x ≠ 0 := fun he => hn' ((hfix x he).symm.trans hpx)
    rw [hpx, QuadraticMap.map_zero, zero_add]
    exact hsq.lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hlx))
  · exact add_pos_of_pos_of_nonneg (hpos hpx) hsq

/-- Every independent meridian adds one positive direction. -/
theorem index_withMeridians {t : ℝ} (ht : t ≠ 0) :
    index (fun _ => True) (withMeridians p L t) =
      index (fun x => L x = 0) p + finrank ℝ L.range :=
  le_antisymm (index_upper p L t) (index_lower p L ht)

/-- The paired directions cancel from the signature, even for dependent meridians
and a degenerate original form. -/
theorem signature_withMeridians {t : ℝ} (ht : t ≠ 0) :
    signature (fun _ => True) (withMeridians p L t) = signature (fun x => L x = 0) p := by
  have hn : (fun z => -withMeridians p L t z) = withMeridians (-p) L (-t) := by
    funext z
    simp only [withMeridians, neg_apply]
    ring
  rw [signature, signature, hn, index_withMeridians p L ht,
    index_withMeridians (-p) L (neg_ne_zero.mpr ht)]
  change ((_ + _ : ℕ) : ℤ) - ((_ + _ : ℕ) : ℤ) =
    (index (fun x => L x = 0) p : ℤ) - index (fun x => L x = 0) (⇑(-p))
  omega

omit [Fintype A] in
/-- Only values on admissible assignments enter the signature. -/
theorem signature_congr (adm : (A → ℝ) → Prop) (f g : (A → ℝ) → ℝ)
    (h : ∀ x, adm x → f x = g x) :
    signature adm f = signature adm g := by
  have e (a b : (A → ℝ) → ℝ) (hab : ∀ x, adm x → a x = b x) : index adm a = index adm b := by
    unfold index
    congr 1
    ext n
    change (∃ W : Submodule ℝ (A → ℝ), finrank ℝ W = n ∧
      ∀ x ∈ W, adm x ∧ (x ≠ 0 → 0 < a x)) ↔ _
    refine exists_congr fun W => and_congr_right fun _ => forall_congr' fun x =>
      forall_congr' fun _ => and_congr_right fun hx => ?_
    rw [hab x hx]
  exact congrArg₂ (fun m n : ℕ => (m : ℤ) - n) (e f g h)
    (e _ _ fun x hx => congrArg Neg.neg (h x hx))

end UMTC.Linking

namespace UMTC.Piece

open LinearMap
open scoped Classical

variable {A : Type}

abbrev coordinate (a : A) : (A → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a

/-- Signed meridian incidence at a cable, using the same tensor word
as in the ribbon evaluation. A band has two oppositely oriented strands. -/
def weight : Cable A → ((A → ℝ) →ₗ[ℝ] ℝ)
  | .band _ => 0
  | .one a => coordinate a
  | .pair a b => coordinate a - coordinate b
  | .triple a b c | .tube (a,b,c) => coordinate a + coordinate b - coordinate c

theorem weight_zero (P : Piece A) (x : A → ℝ) :
    (∀ k : P.Port, weight (P.cable k) x = 0) ↔ P.conserved x := by
  cases P <;> simp [Port, weight, cable, conserved, coordinate, sub_eq_zero]

def crossingForm : Block.Signed A → QuadraticForm ℝ (A → ℝ)
  | (.braid a b _, inv) =>
    (if inv then (-1 : ℝ) else 1) • QuadraticMap.linMulLin (coordinate a) (coordinate b)
  | _ => 0

private theorem crossingForm_apply (r : Block.Signed A) (x : A → ℝ) :
    crossingForm r x = crossing x r := by
  rcases r with ⟨r, s⟩
  cases r <;> cases s <;> simp [crossingForm, crossing, coordinate, smul_apply]

/-- Local contributions from twists and braid crossings. -/
def quadratic : Piece A → QuadraticForm ℝ (A → ℝ)
  | .twist a => QuadraticMap.linMulLin (coordinate a) (coordinate a)
  | .network N => ∑ k, crossingForm (N.word k)
  | _ => 0

theorem quadratic_apply (P : Piece A) (x : A → ℝ) : P.quadratic x = P.form x := by
  cases P <;> simp [quadratic, form, coordinate, sq, sum_apply, crossingForm_apply]

end UMTC.Piece

namespace UMTC.BandLink

open scoped Classical

variable (L : BandLink)

/-- One real weight for each meridian of the geometric exterior. -/
def incidence : (L.Var → ℝ) →ₗ[ℝ] (L.Port → ℝ) :=
  LinearMap.pi (fun k => Piece.weight (L.cable k))

theorem incidence_zero (x : L.Var → ℝ) :
    L.incidence x = 0 ↔ ∀ p ∈ L.pieces, Piece.conserved x p := by
  constructor
  · intro h p hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact (Piece.weight_zero _ _).mp fun k => congrFun h (.inr ⟨j,k⟩)
  · intro h
    funext w
    rcases w with i | ⟨j,k⟩
    · rfl
    · exact (Piece.weight_zero _ _).mpr (h _ (L.pieces.get_mem j)) k

def localForm : QuadraticForm ℝ (L.Var → ℝ) :=
  (L.pieces.map Piece.quadratic).sum

theorem localForm_apply (x : L.Var → ℝ) :
    L.localForm x = (L.pieces.map (Piece.form x)).sum := by
  unfold localForm
  induction L.pieces with
  | nil => simp
  | cons P l ih => simp [ih, Piece.quadratic_apply]

/-- Any exterior contributing the same form on conserved weights gives the
same signature, independently of how its bands and tubes are routed. -/
theorem signature_of_extension (p : QuadraticForm ℝ (L.Var → ℝ))
    (h : ∀ x, (∀ k ∈ L.pieces, Piece.conserved x k) → p x = L.localForm x) :
    Linking.signature (fun _ => True) (Linking.withMeridians p L.incidence 2) = L.signature := by
  rw [Linking.signature_withMeridians p L.incidence (by norm_num : (2 : ℝ) ≠ 0)]
  have he : (fun x => L.incidence x = 0) = (fun x => ∀ k ∈ L.pieces, Piece.conserved x k) :=
    funext fun x => propext (L.incidence_zero x)
  rw [he, signature]
  exact Linking.signature_congr _ _ _ (fun x hx => (h x hx).trans (L.localForm_apply x))

/-- Calculate the signature from the full form including the meridian weights. -/
theorem signature_full :
    Linking.signature (fun _ => True) (Linking.withMeridians L.localForm L.incidence 2) =
      L.signature :=
  L.signature_of_extension L.localForm (fun _ _ => rfl)

end UMTC.BandLink
