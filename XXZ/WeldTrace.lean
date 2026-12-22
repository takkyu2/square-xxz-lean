module

public import XXZ.WeldRail

/-!
# Partial traces, normalization and the forbidden adjacent columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace RailSystem

variable (p : RailSystem α I) {s t : Rail α n}

theorem erase_front (hz : s 0 = t 0) (he : s (Fin.last n) = t (Fin.last n)) :
    ∑ x, p.mix (n+1) (front x s) (front x t) = p.mix n s t := by
  rw [p.mixed hz he]
  conv_rhs => rw [← p.from_left (s 0)]
  simp only [Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [p.mixed (by simp) (by simpa using he),front_zero,front_last,leading,leading,← hz,
    conjTranspose_mul,← Matrix.mul_assoc _ _ (p.edge _ _)ᴴ,trace_mul_comm _ (p.edge _ _)ᴴ]
  simp only [Matrix.mul_assoc]

theorem erase_back (hz : s 0 = t 0) (he : s (Fin.last n) = t (Fin.last n)) :
    ∑ x, p.mix (n+1) (back s x) (back t x) = p.mix n s t := by
  rw [p.mixed hz he]
  conv_rhs => rw [← p.from_right (s (Fin.last n))]
  simp only [Matrix.mul_sum,Matrix.sum_mul,trace_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [p.mixed (by simpa using hz) (by simp),back_zero,back_last,trailing,trailing,← he,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem sum_front (F : Rail α (n+1) → ℝ) :
    ∑ s, F s = ∑ s : Rail α n, ∑ x, F (front x s) := by
  rw [← (Fin.consEquiv (fun _ : Fin ((n+1)+1) => α)).sum_comp F,
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem sum_back (F : Rail α (n+1) → ℝ) :
    ∑ s, F s = ∑ s : Rail α n, ∑ x, F (back s x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin ((n+1)+1) => α)).sum_comp F,
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem mix_zero (s : Rail α 0) : p.mix 0 s s = trace (p.L (s 0) * p.R (s 0)) := by
  rw [p.mixed rfl rfl]
  simp [spanRows]

theorem mix_trace (n) : trace (p.mix n) = p.size := by
  simp only [Matrix.trace,diag_apply]
  induction n with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp only [mix_zero]
    rfl
  | succ n ih =>
    rw [sum_front,← ih]
    exact sum_congr rfl fun s _ => p.erase_front rfl rfl

def record {X : Type} [AddCommGroup X] (O : Rail α n → Tape X) :
    Ensemble (Rail α n) X where
  law := p.size⁻¹ • p.mix n
  psd := (p.mix_psd n).smul (inv_nonneg.mpr p.mass.le)
  total := by rw [trace_smul,mix_trace,smul_eq_mul,size,inv_mul_cancel₀ p.mass.ne']
  out := O

theorem broken {i : Fin n} (hi : p.edge (s i.castSucc) (s i.succ) = 0) :
    p.mix n s s = 0 := by
  have hz : spanRows p.edge s = 0 := by
    apply List.prod_eq_zero
    rw [List.mem_ofFn]
    exact ⟨i,hi⟩
  rw [p.mixed rfl rfl,hz,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,trace_zero]

theorem supported {X : Type} [AddCommGroup X] {O : Rail α n → Tape X}
    (hs : 0 < (p.record O).law s s) (i : Fin n) :
    p.edge (s i.castSucc) (s i.succ) ≠ 0 := by
  intro he
  simp [record,broken p (s := s) (i := i) he] at hs

end RailSystem

end XY.Square.Weld
