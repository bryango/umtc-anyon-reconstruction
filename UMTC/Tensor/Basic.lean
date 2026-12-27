module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

/-!
# Mixed tensors in orthonormal bases

A positive port takes a vector, and a negative port takes its complex conjugate.
A closed diagram pairs every positive port with one negative port.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

abbrev Tensor (I : Type) (p q : ℕ) :=
  (Fin p → I) → (Fin q → I) → ℂ

namespace Tensor

variable {I : Type} {p q : ℕ}

def adj (x : Tensor I p q) : Tensor I q p :=
  fun i j => star (x j i)

def move [Fintype I] (U : I → I → ℂ) (x : Tensor I p q) : Tensor I p q :=
  fun a b => ∑ i, ∑ j, x i j * (∏ u, U (a u) (i u)) * ∏ v, star (U (b v) (j v))

def delta (i j : I) : ℂ := if i = j then 1 else 0

def one (I : Type) : Tensor I 1 1 := fun i j => delta (i 0) (j 0)

def IsUnitary [Fintype I] (U : I → I → ℂ) : Prop :=
  (∀ a b, ∑ i, U a i * star (U b i) = delta a b) ∧
  (∀ i j, ∑ a, U a i * star (U a j) = delta i j)

end Tensor

/-- The numbers of positive and negative ports of each generator. -/
structure Signature (T : Type) where
  pos : T → ℕ
  neg : T → ℕ

namespace Signature

variable {T : Type} (s : Signature T)

abbrev Family (I : Type) := ∀ t : T, Tensor I (s.pos t) (s.neg t)

def signed : Signature (T × Bool) where
  pos t := if t.2 then s.neg t.1 else s.pos t.1
  neg t := if t.2 then s.pos t.1 else s.neg t.1

def double {I : Type} (x : s.Family I) : s.signed.Family I
  | (t, false) => x t
  | (t, true) => Tensor.adj (x t)

abbrev Entry (I : Type) :=
  (t : T) × ((Fin (s.pos t) → I) × (Fin (s.neg t) → I))

def evaluate {I : Type} [Fintype I] (x : s.Family I) (U : I → I → ℂ) (a : s.Entry I) : ℂ :=
  Tensor.move U (x a.1) a.2.1 a.2.2

variable {K : Type}

abbrev Plus (w : K → T) := (k : K) × Fin (s.pos (w k))
abbrev Minus (w : K → T) := (k : K) × Fin (s.neg (w k))

def coeff {I : Type} [Fintype K] (x : s.Family I) (w : K → T)
    (i : s.Plus w → I) (j : s.Minus w → I) : ℂ :=
  ∏ k, x (w k) (fun a => i ⟨k, a⟩) (fun b => j ⟨k, b⟩)

/-- Evaluation of a closed diagram in an orthonormal basis. -/
def contract {I : Type} [Fintype I] [Fintype K] (x : s.Family I) (w : K → T)
    (e : s.Plus w ≃ s.Minus w) : ℂ :=
  ∑ i : s.Plus w → I, ∑ j : s.Minus w → I,
    s.coeff x w i j * ∏ a, Tensor.delta (i a) (j (e a))

def SameContractions {I J : Type} [Fintype I] [Fintype J] (x : s.Family I) (y : s.Family J) : Prop :=
  ∀ (n : ℕ) (w : Fin n → T) (e : s.Plus w ≃ s.Minus w),
    s.contract x w e = s.contract y w e

end Signature

end UMTC
