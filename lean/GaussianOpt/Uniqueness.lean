import GaussianOpt.Lifting
import GaussianOpt.Fock

noncomputable section
open scoped RealInnerProductSpace
namespace GaussianOpt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {ι : Type*} [Fintype ι]
variable {D : ι → Type*} [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! Conditional uniqueness. The lifted inequalities, the normalized
spectral identities, and the fixed-point equation are inputs. -/

structure System (T : ∀ i, Spectrum (D i)) (E : ∀ i, Pairing (D i) H) where
  U : ∀ i, D i →ₗ[ℝ] D i
  strict : ∀ i, strictPositive (U i)
  symm : ∀ i, symmetric (T i).k
  pos : ∀ i, positive (T i).k
  inverse : ∀ i v, (T i).k (v + U i v) = v
  K : ∀ i j, D j →ₗ[ℝ] D i
  eps : ℝ
  margin : 0 < eps
  cross : ∀ i j, j ≠ i → ∀ w, (E i).pull ((E j).embed w) = (1 + eps) • K i j w

theorem unique_zero [DecidableEq ι]
    {T : ∀ i, Spectrum (D i)} {E : ∀ i, Pairing (D i) H}
    (M : System T E) (hb : bound T E) (v : ∀ i, D i)
    (hf : ∀ i, ∑ j ∈ Finset.univ.erase i, M.K i j (v j) = M.U i (v i)) :
    ∀ i, v i = 0 :=
  force_zero E M.U M.strict v M.margin
    (gram T E M.U M.symm M.pos M.inverse hb v)
    (inflated_pull E M.U M.K v M.cross hf)

variable {A : Option ι → Type*}
variable [∀ i, NormedAddCommGroup (A i)] [∀ i, InnerProductSpace ℝ (A i)]

/-- The first case also covers order two by its scalar identity.
The second case uses the complementary spectral data in slot none. -/
def admissible (T : ∀ i, Spectrum (A i)) (E : ∀ i, Pairing (A i) H) : Prop :=
  (∀ i (x : A i), 4 * qf (T i).k x ≤ qf (T i).f x + qf (T i).g x) ∨
  ∃ S : Spectrum (A none), S.realizes ∧ (∀ i, (T (some i)).realizes) ∧
    (∀ z j, qf (S.w j) z + qf ((T none).w j) z = ‖z‖^2) ∧
    (∀ z, qf S.k z + qf (T none).k z = ‖z‖^2) ∧
    secantComparison S (fun i => T (some i)) (fun i => (E (some i)).pull.comp (E none).embed)

theorem comparison_system [DecidableEq ι]
    {T : ∀ i, Spectrum (A i)} {E : ∀ i, Pairing (A i) H}
    {W : Face → Option ι → Type*}
    [∀ j i, NormedAddCommGroup (W j i)] [∀ j i, InnerProductSpace ℝ (W j i)]
    (M : System T E) (l : ∀ j, Lift E (fun i => (T i).w j) (W j))
    (h : admissible T E) (v : ∀ i, A i)
    (hf : ∀ i, ∑ j ∈ Finset.univ.erase i, M.K i j (v j) = M.U i (v i)) :
    ∀ i, v i = 0 := by
  have hw := lift_all T E l
  refine unique_zero M ?_ v hf
  rcases h with h | ⟨S, hs, ht, comp, kc, li⟩
  · exact compare_small T E hw h
  · exact compare_last T E S hs ht comp kc hw li

theorem blocks_of_zero {N F : Type*} [Fintype N] [DecidableEq N]
    [AddCommGroup F] [Module ℝ F] [StarAddMonoid F]
    (v : V) (hv : v = 0)
    (z : N → ℝ) (Y : (N → ℕ) → (N → ℕ) → F)
    (coeff : N → (N → ℕ) → (N → ℕ) → V →ₗ[ℝ] F)
    (hc : ∀ i n m, coeff i n m v =
      Real.sqrt ((n i : ℝ) + 1) • Y (raise i n) m -
      (z i * Real.sqrt (m i : ℝ)) • Y n (lower i m))
    (ha : ∀ n m, Y n m = star (Y m n)) (n m : N → ℕ) :
    Y n m = if n = m then thermal z n • Y 0 0 else 0 := by
  refine fock_blocks z Y ?_ ha n m
  intro i a b
  apply sub_eq_zero.mp
  rw [← hc, hv, map_zero]

end GaussianOpt
