import GaussianOpt.Forcing

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {ι : Type*} [Fintype ι]
variable {D : ι → Type*} [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! Lifting four row bounds to a common space. For a spectral face
one can first embed the mode leg. For a mode face one can instead
embed the spectral leg. Every lift can use its own intermediate space. -/

theorem compression_bound (P : Pairing V H)
    (C : H →ₗ[ℝ] H) (c : V →ₗ[ℝ] V)
    (hs : symmetric C) (hp : positive C)
    (he : ∀ v, C (P.embed v) = P.embed (c v)) (x : H) :
    qf c (P.pull x) ≤ qf C x := by
  have h := hp (x - P.embed (P.pull x))
  rw [qf_sub _ hs, he] at h
  have hy : qf C (P.embed (P.pull x)) = qf c (P.pull x) := by
    unfold qf
    rw [he, P.adjoint, P.left]
  rw [hy, real_inner_comm (P.embed (c (P.pull x))) x, P.adjoint,
    real_inner_comm (P.pull x) (c (P.pull x))] at h
  unfold qf at *
  linarith only [h]

structure Lift (E : ∀ i, Pairing (D i) H) (c : ∀ i, D i →ₗ[ℝ] D i)
    (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] where
  outer : ∀ i, Pairing (V i) H
  innerMap : ∀ i, Pairing (D i) (V i)
  C : ∀ i, V i →ₗ[ℝ] V i
  factor : ∀ i x, (E i).pull x = (innerMap i).pull ((outer i).pull x)
  intertwines : ∀ i v, C i ((innerMap i).embed v) = (innerMap i).embed (c i v)
  symm : ∀ i, symmetric (C i)
  pos : ∀ i, positive (C i)
  row : ∀ x, ∑ i, qf (C i) ((outer i).pull x) ≤ ‖x‖^2

theorem lift_all {W : Face → ι → Type*}
    [∀ j i, NormedAddCommGroup (W j i)] [∀ j i, InnerProductSpace ℝ (W j i)]
    (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H)
    (l : ∀ j, Lift E (fun i => (T i).w j) (W j)) : four T E := by
  intro x j
  refine le_trans (Finset.sum_le_sum ?_) ((l j).row x)
  intro i _
  rw [(l j).factor]
  exact compression_bound ((l j).innerMap i) _ _
    ((l j).symm i) ((l j).pos i) ((l j).intertwines i) _

/-! Passing from the two Gram matrices to the strict estimate. The
off-diagonal product with both minus signs is recorded as hcross.
The input hfixed is the uninflated equation. -/

theorem inflated_pull [DecidableEq ι] (E : ∀ i, Pairing (D i) H)
    (U : ∀ i, D i →ₗ[ℝ] D i) (K : ∀ i j, D j →ₗ[ℝ] D i)
    (v : ∀ i, D i) {eps : ℝ}
    (hcross : ∀ i j, j ≠ i → ∀ w, (E i).pull ((E j).embed w) = (1+eps) • K i j w)
    (hfixed : ∀ i, ∑ j ∈ Finset.univ.erase i, K i j (v j) = U i (v i)) (i : ι) :
    (E i).pull (stack E v) = v i + (1 + eps) • U i (v i) := by
  rw [stack, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      (E i).left, ← hfixed, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  exact hcross i j (Finset.mem_erase.mp hj).1 _

theorem compare_last {A : Option ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, InnerProductSpace ℝ (A i)]
    (T : ∀ i, Spectrum (A i)) (E : ∀ i, Pairing (A i) H)
    (S : Spectrum (A none)) (hs : S.realizes) (ht : ∀ i, (T (some i)).realizes)
    (comp : ∀ z j, qf (S.w j) z + qf ((T none).w j) z = ‖z‖^2)
    (kc : ∀ z, qf S.k z + qf (T none).k z = ‖z‖^2)
    (h : four T E)
    (li : secantComparison S (fun i => T (some i))
      (fun i => (E (some i)).pull.comp (E none).embed)) : bound T E := by
  intro x
  rw [Fintype.sum_option, add_comm]
  refine insert_large S (T none) (E none) (fun i => T (some i)) (fun i => E (some i))
    hs ht comp kc ?_ li x
  intro y j
  have hy := h y j
  rw [Fintype.sum_option, add_comm] at hy
  exact hy

end GaussianOpt
