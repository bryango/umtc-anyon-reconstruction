module

public import UMTC.Surgery.Signature
public import UMTC.Compiler.Suffix
import UMTC.Markov.Writhe
import UMTC.Blowup.Form

/-!
# Weighted writhe of a typed Artin word

A composition carries the input weights to the second word by its
intermediate permutation. Appending straight strands preserves the
crossing contributions from the original word.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit

namespace UMTC.Compiler.Word

variable {A : Type} {n m k : ℕ}

/-- The signed sum of products of the weights at each crossing. -/
def writhe : {n m : ℕ} → Word n m → (Fin n → ℝ) → ℝ
  | _, _, .mk w, x => Crossing.writhe w x

@[simp] theorem writhe_refl (n : ℕ) (x : Fin n → ℝ) :
    (refl n).writhe x = 0 := rfl

@[simp] theorem writhe_last (n : ℕ) (neg : Bool) (x : Fin (n+2) → ℝ) :
    (last n neg).writhe x = (if neg then -1 else 1) * x (Fin.last n).castSucc * x (Fin.last (n+1)) :=
  add_zero _

theorem writhe_trans (w : Word n m) (v : Word m k) (x : Fin n → ℝ) :
    (w.trans v).writhe x = w.writhe x + v.writhe (x ∘ w.perm.symm) := by
  cases w with | mk a =>
    cases v with | mk b =>
      exact Markov.writhe_append a b x

theorem writhe_snoc (w : Word n m) (x : Fin (n+1) → ℝ) :
    w.snoc.writhe x = w.writhe (fun i => x i.castSucc) := by
  cases w with | mk a => exact Crossing.writhe_extend a x

theorem writhe_suffix (w : Word n m) (X : Circuit.Tree A) (x : Fin (X.width n) → ℝ) :
    (w.suffix X).writhe x = w.writhe (fun i => x (X.flat n (.inl i))) := by
  induction X generalizing n m with
  | empty => rfl
  | leaf a =>
    erw [suffix.eq_2, writhe_snoc]
    exact congrArg w.writhe (funext fun i => congrArg x (Tree.flat_leaf_inl n a i).symm)
  | pair X Y ihX ihY =>
    erw [suffix.eq_3, ihY, ihX]
    rfl

end UMTC.Compiler.Word
