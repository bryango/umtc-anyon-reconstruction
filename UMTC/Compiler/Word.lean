module

public import UMTC.Braid.Comb

/-!
# Artin words with source and target widths

A word preserves width. Recording both widths allows composition before the
proof that the two parenthesizations have the same number of strands.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.Compiler

inductive Word : ℕ → ℕ → Type where
  | mk {n : ℕ} (w : List (Crossing n)) : Word n n

namespace Word

variable {n m k : ℕ}

def perm : {n m : ℕ} → Word n m → Fin n ≃ Fin m
  | _, _, .mk w => Crossing.permutation w

def eval : {n m : ℕ} → Word n m → (C : UMTC.Category) → (Model.comb C n ⟶ Model.comb C m)
  | _, _, .mk w, C => Model.braidMapWord C w

def refl (n : ℕ) : Word n n := .mk []

def trans (w : Word n m) (v : Word m k) : Word n k := by
  cases w with | mk x =>
    cases v with | mk y => exact .mk (x ++ y)

def extend (g : Crossing n) : Crossing (n+1) :=
  ⟨g.left, g.right+1, congrArg Nat.succ g.width, g.inverse⟩

/-- Add one straight strand on the right. -/
def snoc : {n m : ℕ} → Word n m → Word (n+1) (m+1)
  | _, _, .mk w => .mk (w.map extend)

/-- Cross the last two strands. -/
def last (n : ℕ) (neg : Bool) : Word (n+2) (n+2) := .mk [⟨n, 0, rfl, neg⟩]

@[simp] theorem perm_refl (n : ℕ) : (refl n).perm = Equiv.refl _ := rfl

@[simp] theorem eval_refl (n : ℕ) (C : UMTC.Category) : (refl n).eval C = 𝟙 _ := rfl

@[simp] theorem perm_trans (w : Word n m) (v : Word m k) :
    (w.trans v).perm = w.perm.trans v.perm := by
  cases w with | mk x =>
    cases v with | mk y =>
      change Crossing.permutation (x ++ y) =
        (Crossing.permutation x).trans (Crossing.permutation y)
      induction x with
      | nil => simp [Crossing.permutation]
      | cons g x ih =>
        rw [List.cons_append, Crossing.permutation, Crossing.permutation, ih, Equiv.trans_assoc]

@[simp] theorem eval_trans (w : Word n m) (v : Word m k) (C : UMTC.Category) :
    (w.trans v).eval C = w.eval C ≫ v.eval C := by
  cases w with | mk x =>
    cases v with | mk y =>
      change Model.braidMapWord C (x ++ y) = Model.braidMapWord C x ≫ Model.braidMapWord C y
      induction x with
      | nil => simp [Model.braidMapWord]
      | cons g x ih => rw [List.cons_append, Model.braidMapWord, Model.braidMapWord,
          ih, CategoryTheory.Category.assoc]

private theorem extend_swap (g : Crossing n) (i : Fin n) :
    (extend g).swap i.castSucc = (g.swap i).castSucc := by
  let a : Fin n := ⟨g.left, by have := g.width; omega⟩
  let b : Fin n := ⟨g.left + 1, by have := g.width; omega⟩
  change Equiv.swap a.castSucc b.castSucc i.castSucc = (Equiv.swap a b i).castSucc
  simp only [Equiv.swap_apply_def, Fin.castSucc_inj, apply_ite Fin.castSucc]

private theorem extend_last (g : Crossing n) : (extend g).swap (Fin.last n) = Fin.last n := by
  let a : Fin n := ⟨g.left, by have := g.width; omega⟩
  let b : Fin n := ⟨g.left + 1, by have := g.width; omega⟩
  change Equiv.swap a.castSucc b.castSucc (Fin.last n) = Fin.last n
  exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm

@[simp] theorem perm_snoc_castSucc (w : Word n m) (i : Fin n) :
    w.snoc.perm i.castSucc = (w.perm i).castSucc := by
  cases w with | mk x =>
    change Crossing.permutation (x.map extend) i.castSucc = (Crossing.permutation x i).castSucc
    induction x generalizing i with
    | nil => rfl
    | cons g x ih =>
      simp only [List.map_cons, Crossing.permutation, Equiv.trans_apply, extend_swap, ih]

@[simp] theorem perm_snoc_last (w : Word n m) :
    w.snoc.perm (Fin.last n) = Fin.last m := by
  cases w with | mk x =>
    change Crossing.permutation (x.map extend) (Fin.last n) = _
    induction x with
    | nil => rfl
    | cons g x ih => simp only [List.map_cons, Crossing.permutation, Equiv.trans_apply,
        extend_last, ih]

private theorem extend_artin (g : Crossing n) (C : UMTC.Category) :
    Model.artin C (extend g) = Model.artin C g ▷ Model.generator C := by
  rcases g with ⟨l, r, rfl, neg⟩
  exact tensorHom_id (Model.surrounded C l neg r) (Model.generator C)

@[simp] theorem eval_snoc (w : Word n m) (C : UMTC.Category) :
    w.snoc.eval C = w.eval C ▷ Model.generator C := by
  cases w with | mk x =>
    change Model.braidMapWord C (x.map extend) = Model.braidMapWord C x ▷ Model.generator C
    induction x with
    | nil => exact (id_whiskerRight _ _).symm
    | cons g x ih =>
      rw [List.map_cons, Model.braidMapWord, Model.braidMapWord, comp_whiskerRight,
        extend_artin, ih]
      rfl

private theorem perm_last (n : ℕ) (neg : Bool) :
    (last n neg).perm = Equiv.swap (Fin.last n).castSucc (Fin.last (n+1)) :=
  Equiv.trans_refl _

@[simp] theorem perm_last_castSucc_castSucc (n : ℕ) (neg : Bool) (i : Fin n) :
    (last n neg).perm i.castSucc.castSucc = i.castSucc.castSucc := by
  rw [perm_last]
  exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last i))
    (Fin.castSucc_ne_last _)

@[simp] theorem perm_last_castSucc (n : ℕ) (neg : Bool) :
    (last n neg).perm (Fin.last n).castSucc = Fin.last (n+1) := by
  rw [perm_last, Equiv.swap_apply_left]

@[simp] theorem perm_last_last (n : ℕ) (neg : Bool) :
    (last n neg).perm (Fin.last (n+1)) = (Fin.last n).castSucc := by
  rw [perm_last, Equiv.swap_apply_right]

@[simp] theorem eval_last (n : ℕ) (neg : Bool) (C : UMTC.Category) :
    (last n neg).eval C = Model.signedBraid (Model.comb C n) neg :=
  CategoryTheory.Category.comp_id _

end Word

end UMTC.Compiler
