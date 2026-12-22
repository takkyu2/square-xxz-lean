module

public import XXZ.WeldFee

/-!
# Forgetting the auxiliary symbols of a finite positive density matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I X : Type} [Fintype I] [AddCommGroup X]

theorem matrix_off_diag {H : Matrix I I ℝ} (hp : H.PosSemidef) (i j : I) :
    |H i j| ≤ √(H i i) * √(H j j) := by
  have ht : H j i = H i j := by
    simpa using congrArg (fun M : Matrix I I ℝ => M i j) hp.isHermitian.eq
  have he : (H i j)^2 ≤ H i i * H j j := by
    refine quadratic_min hp.diag_nonneg hp.diag_nonneg fun r => ?_
    have hv := hp.dotProduct_mulVec_nonneg (Pi.single j 1 - Pi.single i r)
    simp only [star_trivial,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,Matrix.mulVec_single,
      single_dotProduct,Pi.smul_apply,show ∀ u v : ℝ, MulOpposite.op u • v = v*u from fun _ _ => rfl,Matrix.col_apply,ht] at hv
    linarith
  exact le_of_sq_le_sq (by rw [sq_abs,mul_pow,sq_sqrt hp.diag_nonneg,sq_sqrt hp.diag_nonneg]; exact he)
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

structure Ensemble (I X : Type) [Fintype I] [AddCommGroup X] where
  law : Matrix I I ℝ
  psd : law.PosSemidef
  total : trace law = 1
  out : I → Tape X

namespace Ensemble

variable (p : Ensemble I X)

def weight (s : Tape X) := ∑ i with p.out i = s, p.law i i

theorem nonneg (s) : 0 ≤ p.weight s := sum_nonneg fun _ _ => p.psd.diag_nonneg

def words := (univ.image p.out).filter fun s => 0 < p.weight s

theorem seen (s : Tape X) (hs : 0 < p.weight s) :
    ∃ i : I, p.out i = s ∧ 0 < p.law i i := by
  by_contra! hn
  exact hs.not_ge (sum_nonpos (fun i hi => hn i (mem_filter.mp hi).2))

theorem present (s : Tape X) : s ∈ p.words ↔ 0 < p.weight s := by
  refine mem_filter.trans ⟨And.right,fun hs => ?_⟩
  obtain ⟨i,e,_⟩ := p.seen s hs
  exact ⟨mem_image.mpr ⟨i,mem_univ _,e⟩,hs⟩

theorem distribution (F : Tape X → ℝ) :
    ∑ s ∈ p.words, p.weight s * F s = ∑ i, p.law i i * F (p.out i) := by
  rw [sum_subset (show p.words ⊆ univ.image p.out from filter_subset _ _) (by
      intro s _ hs
      have he := not_lt.mp (mt (p.present s).mpr hs)
      rw [le_antisymm he (p.nonneg s),zero_mul])]
  have hm : ∀ i ∈ univ, p.out i ∈ univ.image p.out := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm (fun i => p.law i i * F (p.out i))]
  refine sum_congr rfl fun s _ => ?_
  rw [weight,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def trial : Trial X where
  live := p.words
  amp := fun s => √(p.weight s)
  good := by intro s; rw [present,sqrt_pos]
  nn := fun _ => sqrt_nonneg _
  one := by
    simp_rw [fun s => sq_sqrt (p.nonneg s)]
    have he := p.distribution (fun _ => 1)
    simpa only [mul_one] using he.trans (by simpa only [mul_one,Matrix.trace,diag_apply] using p.total)

theorem trial_sq (s : Tape X) : (p.trial.amp s)^2 = p.weight s := sq_sqrt (p.nonneg s)

theorem cylinder (h : ℕ) (y : X) :
    p.trial.row h y = ∑ i, if p.out i h = y then p.law i i else 0 := by
  rw [Trial.row_eq]
  simp_rw [p.trial_sq]
  simpa only [mul_ite,mul_one,mul_zero,trial] using p.distribution (fun s => if s h = y then 1 else 0)

theorem localized {P : Tape X → Prop} (ht : ∀ i, 0 < p.law i i → P (p.out i)) :
    ∀ s ∈ p.trial.live, P s := by
  intro s hs
  obtain ⟨i,rfl,hi⟩ := p.seen s ((p.present s).mp hs)
  exact ht _ hi

end Ensemble

end XY.Square.Weld
