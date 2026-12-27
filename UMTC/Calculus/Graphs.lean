module

public import UMTC.Calculus.Definitions
import UMTC.Extraction.Restriction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Quantum traces of the elementary ribbon graphs

In a fusion basis a splitting selects a single summand of a tensor product.
Closing a matrix coefficient along a simple object weights that entry by
its quantum dimension. A splitting in an incompatible channel is zero.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {a b c d e f : C.Label} {X Y : Obj C}

private def Picks (v : simple C d ⟶ X) (P : Prop) (x : P → X.ι) : Prop :=
  ∀ p, entry v () p = if h : P then Tensor.delta (x h) p else 0

private theorem Picks.comp {v : simple C d ⟶ X} {P : Prop} {x : P → X.ι}
    (hv : Picks v P x) (g : X ⟶ Y) (p : Y.ι) :
    entry (v ≫ g) () p = if h : P then entry g (x h) p else 0 := by
  erw [entry_comp]
  by_cases h : P <;> simp [hv _, h, Tensor.delta, ite_mul]

private theorem Picks.trace {v : simple C d ⟶ X} {w : simple C d ⟶ Y}
    {P Q : Prop} [Decidable P] [Decidable Q] {x : P → X.ι} {y : Q → Y.ι}
    (hv : Picks v P x) (hw : Picks w Q y) (g : X ⟶ Y) (z : ℂ)
    (hz : ∀ hp hq, entry g (x hp) (y hq) = z) :
    qtrace (v ≫ g ≫ dagger w) = C.d d * (if P ∧ Q then z else 0) := by
  erw [qtrace_simple, hv.comp]
  by_cases hp : P
  · rw [dite_eq_left hp]
    erw [entry_comp]
    have hd (p : Y.ι) : entry (dagger w) p () = star (entry w () p) := rfl
    by_cases hq : Q <;>
      simp [hd, hw _, hp, hq, Tensor.delta, apply_ite star, mul_ite, hz]
  · simp [hp]

private def splitPoint {i : C.Index} (h : C.channel i = (a, b, c)) :
    Pair (simple C a) (simple C b) :=
  ⟨(), (), i, congrArg Prod.fst h, congrArg (fun t => t.2.1) h⟩

private theorem simple_eq {a : C.Label} (x y : (simple C a).ι) : (x = y) ↔ True :=
  iff_true_intro (@Subsingleton.elim Unit _ x y)

private theorem picks_split (C : UMTC.Category) (a b c : C.Label) (i : C.Index) :
    Picks (splitMap C a b c i) (C.channel i = (a, b, c)) splitPoint := by
  intro p
  erw [entry_splitMap]
  by_cases h : C.channel i = (a, b, c)
  · have he : splitPoint h = p ↔ i = p.i :=
      ⟨congrArg Pair.i, fun e => Pair.ext (@Subsingleton.elim Unit _ _ _)
        (@Subsingleton.elim Unit _ _ _) e⟩
    have hc : (C.channel i).2.2 = c := congrArg (fun t => t.2.2) h
    simp only [dite_eq_left h, Tensor.delta, he, hc, and_true, eq_comm]
  · rw [dite_eq_right h, ite_eq_right]
    rintro ⟨rfl, hc⟩
    exact h (Prod.ext p.left (Prod.ext p.right hc))

private def leftPoint {i j : C.Index}
    (h : C.channel i = (a, b, e) ∧ C.channel j = (e, c, d)) :
    Pair (tensor (simple C a) (simple C b)) (simple C c) :=
  ⟨splitPoint h.1, (), j, (congrArg Prod.fst h.2).trans (congrArg (fun t => t.2.2) h.1).symm,
    congrArg (fun t => t.2.1) h.2⟩

private def rightPoint {i j : C.Index}
    (h : C.channel i = (b, c, f) ∧ C.channel j = (a, f, d)) :
    Pair (simple C a) (tensor (simple C b) (simple C c)) :=
  ⟨(), splitPoint h.1, j, congrArg Prod.fst h.2,
    (congrArg (fun t => t.2.1) h.2).trans (congrArg (fun t => t.2.2) h.1).symm⟩

private theorem picks_left (C : UMTC.Category) (a b c d e : C.Label) (i j : C.Index) :
    Picks (leftSplit C a b c d e i j)
      (C.channel i = (a, b, e) ∧ C.channel j = (e, c, d)) leftPoint := by
  intro p
  erw [leftSplit, (picks_split C e c d j).comp]
  by_cases hj : C.channel j = (e, c, d)
  · rw [dite_eq_left hj, entry_tensorMap, entry_id, simple_eq, ite_true, mul_one]
    change (if j = p.i then entry (splitMap C a b e i) () p.x else 0) = _
    erw [picks_split C a b e i p.x]
    by_cases hi : C.channel i = (a, b, e)
    · rw [dite_eq_left hi, dite_eq_left ⟨hi,hj⟩]
      have he : leftPoint (And.intro hi hj) = p ↔ j = p.i ∧ splitPoint hi = p.x :=
        ⟨fun e => ⟨congrArg Pair.i e, congrArg Pair.x e⟩,
          fun e => Pair.ext e.2 (@Subsingleton.elim Unit _ _ _) e.1⟩
      simp only [Tensor.delta, he, ite_and]
    · simp [hi]
  · simp [hj]

private theorem picks_right (C : UMTC.Category) (a b c d f : C.Label) (i j : C.Index) :
    Picks (rightSplit C a b c d f i j)
      (C.channel i = (b, c, f) ∧ C.channel j = (a, f, d)) rightPoint := by
  intro p
  erw [rightSplit, (picks_split C a f d j).comp]
  by_cases hj : C.channel j = (a, f, d)
  · rw [dite_eq_left hj, entry_tensorMap, entry_id, simple_eq, ite_true, one_mul]
    change (if j = p.i then entry (splitMap C b c f i) () p.y else 0) = _
    erw [picks_split C b c f i p.y]
    by_cases hi : C.channel i = (b, c, f)
    · rw [dite_eq_left hi, dite_eq_left ⟨hi,hj⟩]
      have he : rightPoint (And.intro hi hj) = p ↔ j = p.i ∧ splitPoint hi = p.y :=
        ⟨fun e => ⟨congrArg Pair.i e, congrArg Pair.y e⟩,
          fun e => Pair.ext (@Subsingleton.elim Unit _ _ _) e.2 e.1⟩
      simp only [Tensor.delta, he, ite_and]
    · simp [hi]
  · simp [hj]

private theorem one_vertex {I : Type} (i : Fin 1 → I) : ![i 0] = i :=
  funext (Fin.forall_fin_one.mpr rfl)

private theorem two_vertices {I : Type} (i : Fin 2 → I) : ![i 0, i 1] = i :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

/-- Closing the metric, braiding or reassociation graph gives the corresponding
matrix entry times the dimension of the closing simple object. -/
theorem graphValue_eq (C : UMTC.Category) (t : Block C.Label) (i j : Fin t.arity → C.Index) :
    graphValue C t i j = C.d t.output * C.tensors id t i j := by
  rw [C.tensors_whole]
  cases t with
  | metric a b c =>
    simp only [Block.arity] at i j
    have h := (picks_split C a b c (i 0)).trace (picks_split C a b c (j 0))
      (𝟙 _) (Tensor.delta i j) (by
        intro hi hj
        have he : splitPoint hi = splitPoint hj ↔ i = j := by
          constructor
          · intro e
            exact funext (Fin.forall_fin_one.mpr (congrArg Pair.i e))
          · rintro rfl
            rfl
        rw [entry_id, Tensor.delta, he])
    rw [CategoryTheory.Category.id_comp] at h
    simp only [Block.arity, Fin.forall_fin_one]
    exact h
  | braid a b c =>
    simp only [Block.arity] at i j
    simp only [Block.arity, Fin.forall_fin_one]
    refine (picks_split C a b c (i 0)).trace (picks_split C b a c (j 0))
      (braidMap (simple C a) (simple C b)) (C.braidOp i j) ?_
    intro hi hj
    rw [entry_braidMap, ite_eq_left ⟨rfl, rfl⟩]
    change C.braidOp ![i 0] ![j 0] = _
    rw [one_vertex, one_vertex]
  | assoc a b c d e f =>
    simp only [Block.arity] at i j
    simp only [Block.arity, Fin.forall_fin_two]
    refine (picks_left C a b c d e (i 0) (i 1)).trace
      (picks_right C a b c d f (j 0) (j 1))
      (assocMap (simple C a) (simple C b) (simple C c)) (C.assocOp i j) ?_
    intro hi hj
    rw [entry_assocMap, ite_eq_left ⟨rfl, rfl, rfl⟩]
    change C.assocOp ![i 0, i 1] ![j 0, j 1] = _
    rw [two_vertices, two_vertices]

end UMTC.Model
