module

public import UMTC.Tensor.Basic
import UMTC.Tensor.Unitary
import UMTC.Tensor.Wick
import UMTC.CompactMoments
import Mathlib.Algebra.BigOperators.Fin

/-!
# Matching mixed tensors

Evaluate each generator and its adjoint after a common linear transformation
sampled on the unit sphere of matrices.
The complete contractions determine all joint moments of these evaluations.
One can therefore realize the observations at the normalized identity
by a single matrix acting on the other family.
-/

public section

open MeasureTheory
open scoped Classical

namespace UMTC.Signature

noncomputable section

variable {T I : Type} [Fintype I] (s : Signature T)

private abbrev MatrixSphere (I : Type) [Fintype I] :=
  Metric.sphere (0 : EuclideanSpace ℂ (I × I)) 1

private def samples (x : s.Family I) (z : MatrixSphere I) : s.Entry I → ℂ :=
  s.evaluate x (fun i j => z.val (i, j))

private lemma continuous_samples (x : s.Family I) : Continuous (s.samples x) := by
  apply continuous_pi
  intro t
  unfold samples evaluate Tensor.move
  fun_prop

private lemma samples_star (a : s.signed.Entry I) :
    ∃ b : s.signed.Entry I, ∀ (x : s.Family I) (z : MatrixSphere I),
      s.signed.samples (s.double x) z b = star (s.signed.samples (s.double x) z a) := by
  rcases a with ⟨⟨t, _ | _⟩, i, j⟩
  · refine ⟨⟨(t, true), j, i⟩, fun x z => ?_⟩
    exact congrFun (congrFun (Tensor.move_adj (fun i j => z.val (i,j)) (x t)) j) i
  · refine ⟨⟨(t, false), j, i⟩, fun x z => ?_⟩
    have e := congrFun (congrFun (Tensor.move_adj (fun i j => z.val (i,j)) (x t)) i) j
    exact (congrArg star e |>.trans (star_star _)).symm

variable [Nonempty I]

private lemma normalized_delta (I : Type) [Fintype I] [Nonempty I] :
    ∃ (z : MatrixSphere I) (c : ℂ), ∀ i j, c * z.val (i, j) = Tensor.delta i j := by
  let A : EuclideanSpace ℂ (I × I) := WithLp.toLp 2 (fun ij => Tensor.delta ij.1 ij.2)
  have hA : A ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro h
    have : Tensor.delta i i = 0 := congrArg (fun z : EuclideanSpace ℂ (I × I) => z (i,i)) h
    simp [Tensor.delta] at this
  let c : ℂ := ‖A‖
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)
  have hz : c⁻¹ • A ∈ MatrixSphere I := by
    apply mem_sphere_zero_iff_norm.mpr
    exact norm_smul_inv_norm hA
  refine ⟨⟨_, hz⟩, c, fun i j => ?_⟩
  change c * (c⁻¹ * A (i,j)) = A (i,j)
  rw [mul_inv_cancel_left₀ hc]

private lemma integral_samples_eq (x y : s.Family I) (h : s.SameContractions x y)
    (l : List (s.Entry I)) :
    (∫ z, (l.map (s.samples x z)).prod ∂(volume : Measure (EuclideanSpace ℂ (I × I))).toSphere) =
      ∫ z, (l.map (s.samples y z)).prod ∂(volume : Measure (EuclideanSpace ℂ (I × I))).toSphere := by
  let w (k : Fin l.length) := (l.get k).1
  let a (r : s.Plus w) : I := (l.get r.1).2.1 r.2
  let b (r : s.Minus w) : I := (l.get r.1).2.2 r.2
  simp only [← Fin.prod_univ_fun_getElem]
  exact s.integral_coeff_eq x y w a b (h _ w)

/-- Complete contractions of the generators and their adjoints determine a common matrix
taking every generator of the first family to the corresponding generator of the second. -/
theorem exists_move (x y : s.Family I) (h : s.signed.SameContractions (s.double x) (s.double y)) :
    ∃ U : I → I → ℂ, ∀ t, Tensor.move U (x t) = y t := by
  obtain ⟨z, c, hc⟩ := normalized_delta I
  have hm := s.signed.integral_samples_eq _ _ h
  obtain ⟨z', hz'⟩ := compact_moment_match (volume : Measure (EuclideanSpace ℂ (I × I))).toSphere
    (s.signed.samples (s.double y)) (s.signed.samples (s.double x))
    (s.signed.continuous_samples _) (s.signed.continuous_samples _)
    (fun a => by
      obtain ⟨b, hb⟩ := s.samples_star a
      exact ⟨b, hb y, hb x⟩)
    (fun l => (hm l).symm) z
  refine ⟨fun i j => c * z'.val (i, j), fun t => ?_⟩
  funext a b
  have he : Tensor.move (fun i j => z.val (i,j)) (y t) a b =
      Tensor.move (fun i j => z'.val (i,j)) (x t) a b := hz' ⟨(t, false), a, b⟩
  rw [Tensor.move_smul, ← he, ← Tensor.move_smul]
  simp_rw [hc, Tensor.move_delta]

end

end UMTC.Signature
