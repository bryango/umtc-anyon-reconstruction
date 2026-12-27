module

public import UMTC.Wiring.Shapes
public import UMTC.Recouple.Elementary
public import UMTC.Calculus.Pieces

/-!
# The three elementary braids and their reflections

Each block acts on three or eight strands. The matrix coefficient between
its incoming and outgoing vacuum states is the value of the closed graph.
Reflection exchanges those states and conjugates the coefficient.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Wiring

variable {A I : Type}

/-- A fixed braid for each elementary graph, independent of the category. -/
def positiveGate : (t : Block A) → (i j : Fin t.arity → I) →
    Gate (flat cable (sourceShape t i)) (flat cable (targetShape t j))
  | .metric a b c, _, _ => .id (T (.leaf (Sum.inl a)) (.leaf (Sum.inl b)) (.leaf (Sum.inr c)))
  | .braid a b c, _, _ =>
    .par (.over (.leaf (Sum.inl a)) (.leaf (Sum.inl b))) (.id (.leaf (Sum.inr c)))
  | .assoc a b c d e f, _, _ =>
    Recouple.gate (.leaf (Sum.inl a)) (.leaf (Sum.inl b)) (.leaf (Sum.inl c)) (.leaf (Sum.inr d))
      (.leaf (Sum.inl e)) (.leaf (Sum.inr e)) (.leaf (Sum.inl f)) (.leaf (Sum.inr f))

theorem positiveGate_eval (t : Block A) (i j : Fin t.arity → I)
    (C : UMTC.Category) (ρ : A → C.Label) (v : I → C.Index) :
    wave C ρ v (sourceShape t i) ≫ (positiveGate t i j).eval (read C ρ) ≫
      dagger (wave C ρ v (targetShape t j)) =
      graphAt C ρ t (v ∘ i) (v ∘ j) • 𝟙 (unitObj C) := by
  cases t with
  | metric a b c =>
    erw [positiveGate, Gate.eval, CategoryTheory.Category.id_comp]
    exact Recouple.metric_overlap C (ρ a) (ρ b) (ρ c) (v (i (0 : Fin 1))) (v (j (0 : Fin 1)))
  | braid a b c =>
    exact Recouple.braid_overlap C (ρ a) (ρ b) (ρ c) (v (i (0 : Fin 1))) (v (j (0 : Fin 1)))
  | assoc a b c d e f =>
    exact Recouple.overlap C (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) (ρ f)
      (v (i (0 : Fin 2))) (v (i (1 : Fin 2))) (v (j (0 : Fin 2))) (v (j (1 : Fin 2)))

/-- For the adjoint graph use the reflected braid. -/
def signedGate : (t : Block.Signed A) →
    (i : Fin ((Block.sig A).signed.pos t) → I) → (j : Fin ((Block.sig A).signed.neg t) → I) →
    Gate (flat cable (front t i)) (flat cable (back t j))
  | (t,false), i, j => positiveGate t i j
  | (t,true), i, j => (positiveGate t j i).reverse

theorem signedGate_eval (t : Block.Signed A)
    (i : Fin ((Block.sig A).signed.pos t) → I) (j : Fin ((Block.sig A).signed.neg t) → I)
    (C : UMTC.Category) (ρ : A → C.Label) (v : I → C.Index) :
    wave C ρ v (front t i) ≫ (signedGate t i j).eval (read C ρ) ≫
      dagger (wave C ρ v (back t j)) =
      (Block.sig A).double (graphAt C ρ) t (v ∘ i) (v ∘ j) • 𝟙 (unitObj C) := by
  rcases t with ⟨t,_ | _⟩
  · exact positiveGate_eval t i j C ρ v
  · exact Recouple.reverse_overlap C (read C ρ) (positiveGate t j i)
      (wave C ρ v (sourceShape t j)) (wave C ρ v (targetShape t i))
      (positiveGate_eval t j i C ρ v)

/-- One universal braid for the specified occurrence in a network. -/
theorem element (N : Network A) (k : Fin N.size) :
    ∃ g : Gate (flat cable (input N k)) (flat cable (output N k)),
      ∀ (C : UMTC.Category) (ρ : A → C.Label) (v : Out N.word → C.Index),
      wave C ρ v (input N k) ≫ g.eval (read C ρ) ≫ dagger (wave C ρ v (output N k)) =
        N.graph C.toData ρ v k • 𝟙 (unitObj C) := by
  refine ⟨signedGate (I := Out N.word) (N.word k) (fun i => ⟨k,i⟩) (fun j => N.pair.symm ⟨k,j⟩), ?_⟩
  intro C ρ v
  unfold input output
  rw [signedGate_eval, graphAt_double_eq]
  rfl

end UMTC.Wiring
