module

public import UMTC.Geometry.Meridian
public import UMTC.Calculus.Cable

/-!
# Oriented cables

Read transverse coordinates in increasing order. A forward strand carries
the assigned simple object and a backward strand carries its dual.
Two sides of a band thus realize the word (a ⊗ a^*),
while the three strands at a vertex realize ((a ⊗ b) ⊗ c^*).
-/

@[expose] public section

noncomputable section

namespace UMTC.Cable

open Geometry

variable {A : Type}

/-- A color and its direction relative to the tube axis, in transverse order. -/
def strandWord : Cable A → List (A × Bool)
  | .one a => [(a,true)]
  | .band a => [(a,true), (a,false)]
  | .pair a b => [(a,true), (b,false)]
  | .tube (a,b,c) | .triple a b c => [(a,true), (b,true), (c,false)]

def strandObj (C : UMTC.Category) (ρ : A → C.Label) (x : A × Bool) : Model.Obj C :=
  if x.2 then Model.simple C (ρ x.1) else Model.dual (Model.simple C (ρ x.1))

/-- The tensor product with parentheses to the left. -/
def wordObj (C : UMTC.Category) (ρ : A → C.Label) : List (A × Bool) → Model.Obj C
  | [] => Model.unitObj C
  | x :: xs => xs.foldl (fun X y => Model.tensor X (strandObj C ρ y)) (strandObj C ρ x)

theorem obj_eq_wordObj (C : UMTC.Category) (ρ : A → C.Label) (k : Cable A) :
    k.obj C ρ = wordObj C ρ k.strandWord := by
  cases k <;> rfl

def outerPair : Fin 2 ↪ Fin 3 :=
  ⟨fun i => ⟨2 * i.val, by omega⟩, by
    intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (congrArg Fin.val h))⟩

/-- A single strand uses the axis. A pair occupies the outer positions. -/
def slot : (k : Cable A) → Fin k.strandWord.length ↪ Fin 3
  | .one _ => (⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3)
  | .band _ | .pair .. => outerPair
  | .tube _ | .triple .. => Function.Embedding.refl _

/-- The longitudinal parameter read in the indicated direction. -/
def direct : Bool → Length → Length
  | true, t => t
  | false, t => ⟨2 - t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩

theorem direct_involutive (b : Bool) : Function.Involutive (direct b) := by
  intro t
  cases b
  · exact Subtype.ext (sub_sub_cancel (2 : ℝ) t.val)
  · rfl

theorem direct_continuous (b : Bool) : Continuous (direct b) := by
  cases b
  · exact (continuous_const.sub continuous_subtypeVal).subtype_mk _
  · exact continuous_id

variable (k : Cable A) {e : Edge} {w : Point} (T : Tube e w)

def strand (i : Fin k.strandWord.length) : Length → Point :=
  T.tripleStrand (k.slot i) ∘ direct (k.strandWord.get i).2

theorem strand_embedding (i : Fin k.strandWord.length) :
    Topology.IsClosedEmbedding (k.strand T i) :=
  ((T.tripleStrand_embedding _).continuous.comp (direct_continuous _)).isClosedEmbedding
    ((T.tripleStrand_embedding _).injective.comp (direct_involutive _).injective)

theorem strand_range (i : Fin k.strandWord.length) :
    Set.range (k.strand T i) = Set.range (T.tripleStrand (k.slot i)) :=
  (direct_involutive _).surjective.range_comp _

theorem strands_disjoint :
    Pairwise fun i j => Disjoint (Set.range (k.strand T i)) (Set.range (k.strand T j)) := by
  intro i j hij
  rw [strand_range, strand_range]
  exact T.tripleStrand_disjoint (k.slot.injective.ne hij)

theorem meridian_disjoint (i : Fin k.strandWord.length) :
    Disjoint (Set.range T.meridian) (Set.range (k.strand T i)) := by
  rw [strand_range]
  exact T.meridian_disjoint_triple _

/-- The transverse disk meets the cable in exactly one point per letter. -/
theorem section_count :
    (Set.range T.sectionDisk ∩ ⋃ i, Set.range (k.strand T i)).ncard = k.strandWord.length := by
  simp_rw [strand_range]
  exact T.section_intersection_count (triplePoint ∘ k.slot)
    (triplePoint_injective.comp k.slot.injective)

end UMTC.Cable
