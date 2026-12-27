module

public import UMTC.Markov.ArtinOperator
public import UMTC.Markov.Generators
public import UMTC.Markov.ArtinWrithe
public import UMTC.Markov.Conjugation
public import UMTC.Markov.Stabilization
public import UMTC.Markov.Linking
public import UMTC.Markov.WritheStabilize

/-!
# Artin and Markov moves on framed braids

Each elementary move preserves both the uncorrected Kirby sum and the
signature of the linking form. The latter statement is independent
of the ribbon category.
-/

public section

noncomputable section

open CategoryTheory UMTC.Crossing UMTC.Model

namespace UMTC.Markov

variable {n : ℕ} {w v : List (Crossing n)}

theorem braidSum_artin (C : UMTC.Category) (h : Artin w v) (f : Crossing.Cycle w → ℤ) :
    C.toData.braidSum (h.replace f) = C.toData.braidSum ⟨n,w,f⟩ := by
  apply braidSum_transport
  intro x
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  change qtrace (colorMap C n (x ∘ cycle w) ≫ braidMapWord C v) =
    qtrace (colorMap C n (x ∘ cycle w) ≫ braidMapWord C w)
  rw [h.eval C]

private theorem form_of_same_writhe (u w : List (Crossing n))
    (e : Crossing.Cycle u ≃ Crossing.Cycle w) (f : Crossing.Cycle w → ℤ)
    (h : ∀ x : Crossing.Cycle w → ℝ, writhe u ((x ∘ e) ∘ cycle u) = writhe w (x ∘ cycle w)) :
    PreservesForm (transport u w e f 0) ⟨n,w,f⟩ e := by
  apply form_of_writhe
  intro x
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, h]

theorem form_artin (h : Artin w v) (f : Crossing.Cycle w → ℤ) :
    PreservesForm (h.replace f) ⟨n,w,f⟩ h.cycles := by
  apply form_of_same_writhe
  intro x
  exact (h.writhe (x ∘ cycle w)).symm

theorem form_rotate (u v : List (Crossing n)) (f : Crossing.Cycle (u ++ v) → ℤ) :
    PreservesForm (rotate u v f) ⟨n,u ++ v,f⟩ (rotatedCycles u v) :=
  form_of_same_writhe _ _ _ f (writhe_rotate u v)

theorem form_conjugate (w u : List (Crossing n)) (f : Crossing.Cycle w → ℤ) :
    PreservesForm (conjugate w u f) ⟨n,w,f⟩ (conjugatedCycles w u) :=
  form_of_same_writhe _ _ _ f (writhe_conjugate w u)

theorem form_stabilize (w : List (Crossing (n+1))) (f : Crossing.Cycle w → ℤ) (neg : Bool) :
    PreservesForm (stabilize w f neg) ⟨n+1,w,f⟩ (stabilizedCycles w neg) :=
  form_of_writhe _ _ _ f _ (writhe_stabilize w neg)

theorem signature_artin (h : Artin w v) (f : Crossing.Cycle w → ℤ) :
    (h.replace f).signature = (FramedBraid.mk n w f).signature :=
  (form_artin h f).signature_eq

theorem signature_rotate (u v : List (Crossing n)) (f : Crossing.Cycle (u ++ v) → ℤ) :
    (rotate u v f).signature = (FramedBraid.mk n (u ++ v) f).signature :=
  (form_rotate u v f).signature_eq

theorem signature_conjugate (w u : List (Crossing n)) (f : Crossing.Cycle w → ℤ) :
    (conjugate w u f).signature = (FramedBraid.mk n w f).signature :=
  (form_conjugate w u f).signature_eq

theorem signature_stabilize (w : List (Crossing (n+1))) (f : Crossing.Cycle w → ℤ)
    (neg : Bool) :
    (stabilize w f neg).signature = (FramedBraid.mk (n+1) w f).signature :=
  (form_stabilize w f neg).signature_eq

end UMTC.Markov
