module

public import UMTC.Foundation.Data
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recovering the generator coefficients from the supported blocks

For a nonzero entry the six edge labels of an associator graph are
uniquely determined by its four indices. The same holds for a crossing.
-/

public section

noncomputable section

open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)
  (f : B.fusion.FM) (r : B.fusion.RM)

theorem data_r (ht : B.fusion.RSupports r) : (M.data f r).r = r := by
  funext i j
  let x : Fin 3 → A.Label := ![A.a i, A.b i, A.c i]
  let C := M.data f r
  have hr : C.r i j = ∑ y : Fin 3 → A.Label,
      C.tensors id (.braid (y 0) (y 1) (y 2)) ![i] ![j] := by
    have eval (s : (Fin 3 → A.Label) → (Fin 1 → A.Index) → (Fin 1 → A.Index) → ℂ) :
        (∑ y, s y) ![i] ![j] = ∑ y, s y ![i] ![j] := by simp only [Finset.sum_apply]
    exact eval (fun y => C.tensors id (.braid (y 0) (y 1) (y 2)))
  rw [hr, Fintype.sum_eq_single x]
  · unfold UMTC.Data.tensors
    split
    · rfl
    · rename_i h
      symm
      by_contra hn
      obtain ⟨ha, hb, hc⟩ := ht hn
      exact h ⟨fun k => by fin_cases k; rfl,
        fun k => by fin_cases k; exact Prod.ext hb.symm (Prod.ext ha.symm hc.symm)⟩
  · intro y hy
    unfold UMTC.Data.tensors
    split
    · rename_i h
      have h0 : A.ch i = (y 0, y 1, y 2) := h.1 (0 : Fin 1)
      exact (hy (by
        funext k
        fin_cases k <;> simp [x, Raw.a, Raw.b, Raw.c, h0])).elim
    · rfl

theorem data_f (hs : B.fusion.FSupports f) : (M.data f r).f = f := by
  funext i j k l
  let x : Fin 6 → A.Label := ![A.a i, A.b i, A.b j, A.c j, A.c i, A.c k]
  let C := M.data f r
  have hf : C.f i j k l = ∑ y : Fin 6 → A.Label,
      C.tensors id (.assoc (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) ![i,j] ![k,l] := by
    have eval (s : (Fin 6 → A.Label) → (Fin 2 → A.Index) → (Fin 2 → A.Index) → ℂ) :
        (∑ y, s y) ![i,j] ![k,l] = ∑ y, s y ![i,j] ![k,l] := by simp only [Finset.sum_apply]
    exact eval (fun y => C.tensors id (.assoc (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)))
  rw [hf, Fintype.sum_eq_single x]
  · unfold UMTC.Data.tensors
    split
    · rfl
    · rename_i h
      symm
      by_contra hn
      obtain ⟨hu, hv, ha, hb, hc, hd⟩ := hs hn
      apply h
      constructor
      · intro p
        fin_cases p
        · rfl
        · exact Prod.ext hu.symm (Prod.ext rfl rfl)
      · intro p
        fin_cases p
        · exact Prod.ext hb.symm (Prod.ext hc.symm rfl)
        · exact Prod.ext ha.symm (Prod.ext hv.symm hd.symm)
  · intro y hy
    unfold UMTC.Data.tensors
    split
    · rename_i h
      have h0 : A.ch i = (y 0, y 1, y 4) := h.1 (0 : Fin 2)
      have h1 : A.ch j = (y 4, y 2, y 3) := h.1 (1 : Fin 2)
      have h2 : A.ch k = (y 1, y 2, y 5) := h.2 (0 : Fin 2)
      exact (hy (by
        funext p
        fin_cases p <;> simp [x, Raw.a, Raw.b, Raw.c, h0, h1, h2])).elim
    · rfl

end UMTC.Foundation.Raw.Basis.Duality.Modular
