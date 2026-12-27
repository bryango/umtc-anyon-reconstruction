module

public import UMTC.Foundation.Braid
public import UMTC.Foundation.Presentation
public import UMTC.Intrinsic.Braid
import UMTC.Intrinsic.WeightsMap

/-!
# The surgery sum is unchanged on choosing fusion coordinates

The objects and structure maps are unchanged. The identity, twist and
colored braid trace computations therefore agree on the original category.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory)

theorem strand_eq (a : C.Label) : C.strand a = C.presentation.strand a := rfl

theorem qtrace_eq {X : C.Carrier} (f : X ⟶ X) : C.qtrace f = C.presentation.qtrace f :=
  (C.unit_schur _).unique (C.trace_eq_smul f) (C.presentation.trace_eq_smul f)

theorem d_eq (a : C.Label) : C.d a = C.presentation.d a :=
  (C.presentation.qtrace_eq_of_trace (𝟙 (C.strand a)) (C.dim_trace a)).symm

theorem D_eq : C.D = C.presentation.D := by
  rw [C.presentation.D_eq]
  change _ = C.duals.totalC
  unfold Foundation.Raw.Basis.Duality.totalC Foundation.Raw.Basis.Duality.total
  rw [C.duals_dim]
  rfl

theorem twist_eq (a : C.Label) : C.twist a = C.presentation.twist a := by
  unfold twist PresentedCategory.twist
  rw [C.qtrace_eq, C.d_eq]
  rfl

theorem anomaly_eq : C.anomaly = C.presentation.system.anomaly := by
  rw [← C.presentation.anomaly_eq]
  unfold anomaly PresentedCategory.anomaly
  simp only [C.d_eq, C.twist_eq, C.D_eq]
  rfl

theorem braidGenerator_eq : C.braidGenerator = C.presentation.braidGenerator := rfl

theorem braidProjection_eq (a : C.Label) :
    C.braidProjection a = C.presentation.braidProjection a := rfl

theorem braidComb_eq (n : ℕ) : C.braidComb n = C.presentation.braidComb n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (· ⊗ C.braidGenerator) ih

private theorem extend_heq {X Y : C.Carrier} (e : X = Y)
    {f : X ⟶ X} {g : Y ⟶ Y} (h : HEq f g) (w : C.braidGenerator ⟶ C.braidGenerator) :
    HEq (f ⊗ₘ w) (g ⊗ₘ w) := by
  subst Y
  cases h
  rfl

private theorem comp_heq {X Y : C.Carrier} (e : X = Y)
    {f g : X ⟶ X} {f' g' : Y ⟶ Y} (h : HEq f f') (k : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst Y
  cases h
  cases k
  rfl

private theorem trace_heq {X Y : C.Carrier} (e : X = Y)
    {f : X ⟶ X} {g : Y ⟶ Y} (h : HEq f g) :
    C.qtrace f = C.presentation.qtrace g := by
  subst Y
  cases h
  exact C.qtrace_eq f

theorem braidColor_heq (n : ℕ) (x : Fin n → C.Label) :
    HEq (C.braidColor n x) (C.presentation.braidColor n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact C.extend_heq (C.braidComb_eq n) (ih (Fin.init x)) (C.braidProjection (x (Fin.last n)))

private theorem signed_heq {X Y : C.Carrier} (e : X = Y) (neg : Bool) :
    HEq (C.braidSigned X neg) (C.presentation.braidSigned Y neg) := by
  subst Y
  rfl

private theorem surrounded_heq (l : ℕ) (neg : Bool) (r : ℕ) :
    HEq (C.braidSurrounded l neg r) (C.presentation.braidSurrounded l neg r) := by
  induction r with
  | zero => exact C.signed_heq (C.braidComb_eq l) neg
  | succ r ih => exact C.extend_heq (C.braidComb_eq (l+2+r)) ih (𝟙 _)

theorem braidArtin_heq {n : ℕ} (g : Crossing n) :
    HEq (C.braidArtin g) (C.presentation.braidArtin g) := by
  rcases g with ⟨l,r,rfl,b⟩
  exact C.surrounded_heq l b r

theorem braidWord_heq {n : ℕ} (w : List (Crossing n)) :
    HEq (C.braidWord w) (C.presentation.braidWord w) := by
  induction w with
  | nil =>
    have hid {X Y : C.Carrier} (e : X = Y) : HEq (𝟙 X) (𝟙 Y) := by cases e; rfl
    exact hid (C.braidComb_eq n)
  | cons g w ih => exact C.comp_heq (C.braidComb_eq n) (C.braidArtin_heq g) ih

theorem closedBraid_eq {n : ℕ} (w : List (Crossing n)) (x : Fin n → C.Label) :
    C.closedBraid w x = C.presentation.closedBraid w x :=
  C.trace_heq (C.braidComb_eq n)
    (C.comp_heq (C.braidComb_eq n) (C.braidColor_heq n x) (C.braidWord_heq w))

theorem surgeryBraid_eq (b : FramedBraid) :
    C.surgeryBraid b = C.presentation.surgeryBraid b := by
  unfold surgeryBraid PresentedCategory.surgeryBraid
  simp only [C.D_eq, C.d_eq, C.twist_eq, C.closedBraid_eq]
  rfl

end UMTC.UnitaryModularCategory
