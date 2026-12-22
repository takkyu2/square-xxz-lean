module

public import XXZ.WallMoments
public import XXZ.ThermalLog

/-!
# Volume-uniform control of the entire grand-canonical heat trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

variable {v : Coeff (Edge L)} {q β : ℝ}

theorem enlarged_trace
    (hq : (q:ℂ) = offset (K/2) v b) (n : ℕ) :
    ((enlarged t K q L)^n).trace = ((transfer boundary (K/2) t v b)^n).trace := by
  rw [← trace_conjugate (field v)]
  have he : changeBase (field v) (enlarged t K q L) = transfer boundary (K/2) t v b := by
    rw [changeBase,enlarged,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,cancel,hq]
    rfl
  rw [he]

theorem trace_bound (hs : Solution boundary (K/2) t v)
    (hq : (q:ℂ) = offset (K/2) v b) (hb : K/2 * Fintype.card (Edge L) < b)
    (hc : K/2 * Fintype.card (Edge L) ≤ q) (n : ℕ) :
    ((physical t K q L)^n).trace.re ≤
      2 * ∑ F : Index (Edge L), (b - (K/2-32*t)*F.card) ^ n := by
  have hd (F : Index (Edge L)) : 0 < b - (K/2-32*t)*F.card := by
    have hf := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ F) : (F.card:ℝ) ≤ Fintype.card (Edge L)) hs.hh.le
    have ht := hs.pos
    nlinarith [show 0 ≤ t*F.card by positivity]
  have he := spin_trace hs.pos hs.hh hc n
  rw [enlarged_trace hq] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (Circuit.row_trace hd (transfer_bound hs.reg hs.pos hs.hh hs.tame hs.eqn hb.le) n))
    (by norm_num))

theorem full_bound (hs : Solution boundary (K/2) t v)
    (hL : Even (L+3)) (hβ : 0 < β) :
    Real.exp (β * (-boxPressure t K (2*K) L * volume L)) *
      Heat.Z β (hamiltonian t K (2*K) L) ≤
      2 * ∑ F : Index (Edge L), Real.exp (-β * (K/2-32*t)*F.card) := by
  let u := (-boxPressure t K (2*K) L + K) * volume L
  let b := K/2 * Fintype.card (Edge L) + |u| + 1
  let q := b + u
  have hq : (q:ℂ) = offset (K/2) v b := by rw [offset,vacuum_exact hs hL]; exact Complex.ofReal_add ..
  have hb : K/2 * Fintype.card (Edge L) < b := by unfold b; linarith [abs_nonneg u]
  have hc : K/2 * Fintype.card (Edge L) ≤ q := by unfold q b; linarith [neg_le_abs u]
  have he := Circuit.exp_bound (trace_bound hs hq hb hc) hβ
  let E := -boxPressure t K (2*K) L * volume L
  have hz : physical t K q L = ((b+E:ℝ):ℂ) • (1:Op (Site L)) - hamiltonian t K (2*K) L := by
    rw [physical,center,← sub_sub,sub_right_comm,← sub_smul,← Complex.ofReal_sub]
    rw [show q - K*volume L = b+E by unfold q u E; ring]
  rw [hz,Circuit.exp_shift, mul_add,Real.exp_add,mul_assoc] at he
  have hx (F : Index (Edge L)) :
      β * (b - (K/2-32*t)*F.card) = β*b + -β*(K/2-32*t)*F.card := by ring
  simp only [hx,Real.exp_add,← Finset.mul_sum] at he
  rw [mul_left_comm (2:ℝ)] at he
  exact le_of_mul_le_mul_left he (Real.exp_pos (β*b))

end XY.Square.Walls
