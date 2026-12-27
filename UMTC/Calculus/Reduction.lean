module

public import UMTC.Calculus.Cutting
public import UMTC.Calculus.Pieces
import UMTC.Calculus.Elementary
import UMTC.Braid.Evaluation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Factorization of the Kirby sum

After the local insertions the sums over independent fusion bases factor
over the separate balls. The result is the band formula used in reconstruction.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC

namespace BandLink

variable (L : BandLink) (C : UMTC.Category) (ρ : L.Var → C.Label)

theorem sum_separated :
    (∑ v : L.Choices C, L.separated C ρ (L.decorate C ρ v)) =
      (∏ a, C.d (ρ a)) *
        ∏ j : L.Ball, ∑ v : (L.pieces.get j).Choices C,
          (L.pieces.get j).separated C ρ (fun k =>
            ((L.pieces.get j).cable k).decorate C ρ (v k)) := by
  let f := fun (j : L.Ball) (v : (L.pieces.get j).Choices C) =>
    (L.pieces.get j).separated C ρ (fun k => ((L.pieces.get j).cable k).decorate C ρ (v k))
  change _ = (∏ a, C.d (ρ a)) * ∏ j, ∑ v, f j v
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (L.distribute C) _ _ fun v => ?_
  simp only [separated, Model.qtrace_id_simple]
  rfl

theorem prod_factors :
    (∏ k : L.Port, (L.cable k).factor C ρ) =
    Piece.bands C.toData ρ (L.pieces.flatMap Piece.marks) *
      ∏ j : L.Ball, ∏ i : (L.pieces.get j).Port, ((L.pieces.get j).cable i).factor C ρ := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma, Piece.bands,
    ← Fin.prod_univ_fun_getElem]
  rfl

theorem separated_eq :
    (∏ k, (L.cable k).factor C ρ) *
      (∑ v : L.Choices C, L.separated C ρ (L.decorate C ρ v)) =
    (∏ a, C.d (ρ a)) * ((L.pieces.map (Piece.value C.toData ρ)).prod *
      Piece.bands C.toData ρ (L.pieces.flatMap Piece.marks)) := by
  rw [L.prod_factors, L.sum_separated, ← Fin.prod_univ_fun_getElem]
  have h : (∏ j : L.Ball, Piece.value C.toData ρ (L.pieces.get j)) =
      ∏ j : L.Ball, (∏ i, ((L.pieces.get j).cable i).factor C ρ) *
        ∑ v : (L.pieces.get j).Choices C, (L.pieces.get j).separated C ρ
          (fun k => ((L.pieces.get j).cable k).decorate C ρ (v k)) :=
    Finset.prod_congr rfl fun j _ => ((L.pieces.get j).expand C ρ).symm
  rw [Finset.prod_mul_distrib] at h
  change _ = _ * ((∏ j : L.Ball, Piece.value C.toData ρ (L.pieces.get j)) * _)
  rw [h]
  ac_rfl

end BandLink

namespace LinkExterior

variable {C : UMTC.Category} (E : LinkExterior C)

/-- Full surgery evaluation starting with a color on each component. -/
theorem surgery_eq (L : BandLink) : E.surgery L = C.bandSum L := by
  unfold surgery Data.bandSum
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [E.meridians, E.cut, L.separated_eq, Finset.prod_mul_distrib, mul_assoc]

theorem raw_eq (P : Surgery) : E.raw P = C.kirbySum P := by
  cases P with
  | braid b => exact Model.surgeryBraid_eq C b
  | bands L => exact E.surgery_eq L

theorem partition_eq (σ : SurgerySignature) (P : Surgery) :
    E.partition σ P = C.toData.Z σ P := by
  rw [partition, E.raw_eq, Data.Z]

/-- Routing the connecting tubes cannot change the result of the Kirby sum. -/
theorem independent (E' : LinkExterior C) (σ : SurgerySignature) :
    E.partition σ = E'.partition σ := by
  funext P
  rw [partition_eq, partition_eq]

end LinkExterior

end UMTC
