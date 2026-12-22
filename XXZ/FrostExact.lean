module

public import XXZ.FrostCap

/-!
# Exact temporal growth bound by subdivision at a fixed field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

theorem conjugate_mul (f : Field X) (A B : Op X) :
    conjugate f A * conjugate f B = conjugate f (A*B) := by
  have h := gauge_inv (-f)
  rw [neg_neg] at h
  simp only [conjugate,mul_assoc]
  rw [← mul_assoc (gauge (-f)) (gauge f),h,one_mul]

theorem conjugate_pow (f : Field X) (A : Op X) (n : ℕ) :
    conjugate f A ^ n = conjugate f (A^n) := by
  induction n with
  | zero => simp [conjugate,gauge_inv]
  | succ n ih => rw [pow_succ,ih,conjugate_mul,pow_succ]

theorem gate_plain (t K β : ℝ) (f : Field (Site L)) :
    gate t K β 0 f = conjugate f (Crown.raw t K β L) := by
  simp [gate,diag]

theorem gate_pow (t K β : ℝ) (f : Field (Site L)) (hn : 0 < n) :
    gate t K (dt n*β) 0 f ^ n = gate t K β 0 f := by
  rw [gate_plain,gate_plain,conjugate_pow,Crown.raw,Crown.raw,← Matrix.exp_nsmul,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_mul,← mul_assoc,
    ← Complex.ofReal_natCast,← Complex.ofReal_mul,dt,mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one,one_mul]

theorem Cap.exact {f : Field (Site L)} (h : Cap t K 0 f a) (hb : 0 < β) :
    ‖gate t K β 0 f‖ ≤ Real.exp (β * (top t K L + a)) := by
  have he : Tendsto (fun ε : ℝ => Real.exp (β * (top t K L + a + ε))) (𝓝[>] 0)
      (𝓝 (Real.exp (β*(top t K L + a)))) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Set.Ioi (0:ℝ)) (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).const_add (top t K L + a)).const_mul β).rexp
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n,hn,hp⟩ := ((h.growth hb hε).and (eventually_gt_atTop (0:ℕ))).exists
  rw [← gate_pow _ _ _ f hp]
  refine (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hn n).trans_eq ?_)
  rw [← Real.exp_nat_mul,← mul_assoc,← mul_assoc,dt,mul_inv_cancel₀ (by positivity),one_mul]

end XY.Square.Frost
