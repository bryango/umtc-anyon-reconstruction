module

public import UMTC.Detection.LinkUniversalNames
public import UMTC.Detection.LinkUniversalMap
public import UMTC.Detection.LinkUniversalTests
public import UMTC.Wiring.Framed
import UMTC.Surgery.Support
import UMTC.Probe.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# One marked link for all assignments, including repeated colors

First substitute a common representative for the names on each matched
pair of legs. The resulting compatible network has a closed braid.
Take its disjoint union with the equality tests on the original names.
The tests kill exactly the inconsistent assignments, for which the
tensor contraction vanishes by support in the fusion channels.
-/

public section

noncomputable section

open UMTC.Circuit
open scoped Classical ComplexOrder

namespace UMTC.Wiring

variable {A : Type} {n : ℕ} (w : Fin n → Block.Signed A) (p : Out w ≃ In w)

/-- A mismatch after applying the colors makes the contraction vanish. -/
theorem color_mismatch (C : Data) (ρ : A → C.Label)
    (h : ¬∀ i, Channel.map ρ (src w i) = Channel.map ρ (tgt w (p i))) :
    (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p = 0 := by
  have hz := incompatible_zero C id Function.injective_id
    (mapWord w ρ) (mapPair w p ρ) (mt (mapCompatible_iff w p ρ).mp h)
  rw [contract_map] at hz
  exact hz

/-- One marked braid computes the contraction for every assignment of the
names. Its strictly positive real factor depends only on the dimensions. -/
theorem realize_positive :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option (A ⊕ A))
        (W : ∀ C : UMTC.Category, (A → C.Label) → ℝ),
      (∀ k, b.framing k = 0) ∧
      (∀ C ρ, 0 < W C ρ) ∧
      (∀ {C B : UMTC.Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        b.marked C m (Sum.elim ρ (C.duality.dual ∘ ρ)) =
          (W C ρ : ℂ) * (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p := by
  obtain ⟨r,hr,hρ⟩ := representatives w p
  let N : Network A :=
    ⟨n, mapWord w r, mapPair w p r, (mapCompatible_iff w p r).mpr hr⟩
  obtain ⟨X,f,hf⟩ := equalities w p
  obtain ⟨Y,g,hg⟩ := N.realize_formal
  obtain ⟨b,m,hb,hm⟩ := (f.par g).framed
  let k := 3 * Fintype.card (Out w)
  have hw (C : UMTC.Category) (ρ : A → C.Label) : 0 < C.D ^ k * N.weight C ρ :=
    mul_pos (pow_pos (Complex.zero_lt_real.mpr C.total_pos) k) (N.weight_pos C ρ)
  refine ⟨b,m,fun C ρ => (C.D ^ k * N.weight C ρ).re,hb,?_,?_,?_⟩
  · exact fun C ρ => (Complex.pos_iff.mp (hw C ρ)).1
  · intro C B ρ σ hD hd
    exact congrArg Complex.re (congrArg₂ (· * ·) (congrArg (· ^ k) hD) (N.weight_eq hD hd))
  · intro C ρ
    have hs : (fun a => Model.simple C (Sum.elim ρ (C.duality.dual ∘ ρ) a)) = read C ρ := by
      funext a
      cases a <;> rfl
    rw [hm, hs, ← Complex.eq_re_of_ofReal_le (r := 0) (hw C ρ).le]
    erw [Gate.eval, Model.qtrace_tensor, hf, hg]
    split
    · rename_i h
      have he := contract_map w p r C.toData ρ
      rw [hρ C.Label ρ h] at he
      rw [← mul_assoc]
      exact congrArg (_ * ·) he
    · rename_i h
      rw [color_mismatch w p C.toData ρ h, mul_zero, zero_mul]

/-- The complex scalar form of the same realization. -/
theorem realize_universal :
    ∃ (b : FramedBraid) (m : Crossing.Cycle b.word → Option (A ⊕ A))
        (W : ∀ C : UMTC.Category, (A → C.Label) → ℂ),
      (∀ k, b.framing k = 0) ∧
      (∀ C ρ, W C ρ ≠ 0) ∧
      (∀ {C B : UMTC.Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        b.marked C m (Sum.elim ρ (C.duality.dual ∘ ρ)) =
          W C ρ * (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p := by
  obtain ⟨b,m,W,hb,hpos,heq,h⟩ := realize_positive w p
  exact ⟨b,m,fun C ρ => W C ρ,hb,fun C ρ => Complex.ofReal_ne_zero.mpr (hpos C ρ).ne',
    fun hD hd => congrArg Complex.ofReal (heq hD hd),h⟩

end UMTC.Wiring
