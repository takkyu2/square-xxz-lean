module

public import XXZ.Sheet.Strip.Check

/-!
# Dual error bounds for a transfer across one column

A right environment is tested on two vectors. A left environment is
paired with every such right environment. The two transfers are adjoint
even when the physical insertion is a real skew matrix.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Transfer

open Matrix Finset

variable {d f : Type} [Fintype d] [Fintype f]

def inner (X Y : Mat d) := (Xᴴ * Y).trace

def send (T U : f → Mat d) (X : Mat d) := ∑ i, (T i)ᴴ * X * U i

def receive (T U : f → Mat d) (Y : Mat d) := ∑ i, T i * Y * (U i)ᴴ

def energy (x : d → ℝ) := x ⬝ᵥ x

def Capacity (T : f → Mat d) (b : ℝ) : Prop :=
  ∀ u, ∑ i, energy ((T i)ᴴ *ᵥ u) ≤ b * energy u

def Tests (Y : Mat d) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u v, 2 * |u ⬝ᵥ (Y *ᵥ v)| ≤ c * (energy u + energy v)

def Prices (X : Mat d) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ (Y : Mat d) (c : ℝ), Tests Y c → |inner X Y| ≤ e * c

theorem inner_eq (X Y : Mat d) : inner X Y = ∑ i, ∑ j, X i j * Y i j := by
  unfold inner
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,star_trivial]
  exact sum_comm

theorem dual (T U : f → Mat d) (X Y : Mat d) :
    inner (send T U X) Y = inner X (receive T U Y) := by
  rw [inner,inner,send,receive,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc]

theorem vector_form (A B Y : Mat d) (u v : d → ℝ) :
    u ⬝ᵥ ((A * Y * Bᴴ) *ᵥ v) = (Aᴴ *ᵥ u) ⬝ᵥ (Y *ᵥ (Bᴴ *ᵥ v)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    conjTranspose_eq_transpose_of_trivial A, mulVec_transpose]

theorem energy_pos (u : d → ℝ) : 0 ≤ energy u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem cap_of_gram [DecidableEq d] {T : f → Mat d} {b : ℝ}
    (h : (b • (1:Mat d) - gram T).PosSemidef) : Capacity T b := by
  intro u
  have he := h.dotProduct_mulVec_nonneg u
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul,gram,sum_mulVec,dotProduct_sum] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec,dotProduct_mulVec,energy,conjTranspose_eq_transpose_of_trivial,mulVec_transpose]

theorem cap_of_defect [DecidableEq d] {T : f → Mat d} {e : ℝ}
    (h : ∀ i, ∑ j, |(gram T - 1) i j| ≤ e) : Capacity T (1+e) := by
  apply cap_of_gram
  have he := Reflection.row_upper ((gram_positive T).isHermitian.sub isHermitian_one) h
  convert he using 1
  rw [add_smul,one_smul]
  abel

variable {T U : f → Mat d} {X Y : Mat d} {b c e : ℝ}

theorem Tests.receive (h : Tests Y c) (hb : 0 ≤ b) (hT : Capacity T b) (hU : Capacity U b) :
    Tests (Transfer.receive T U Y) (b*c) := by
  refine ⟨mul_nonneg hb h.1,fun u v => ?_⟩
  rw [Transfer.receive, sum_mulVec, dotProduct_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum (g := fun i => c * (energy ((T i)ᴴ *ᵥ u) + energy ((U i)ᴴ *ᵥ v)))
    (fun i _ => ?_)).trans ?_
  · rw [vector_form]
    exact h.2 _ _
  · rw [← Finset.mul_sum, sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hT u) (hU v)) h.1).trans_eq (by ring)

theorem Prices.send (h : Prices X e) (hb : 0 ≤ b) (hT : Capacity T b) (hU : Capacity U b) :
    Prices (Transfer.send T U X) (e*b) := by
  refine ⟨mul_nonneg h.1 hb,fun Y c hc => ?_⟩
  rw [dual,mul_assoc]
  exact h.2 _ _ (hc.receive hb hT hU)

end Strip.Transfer

end SquareBand
