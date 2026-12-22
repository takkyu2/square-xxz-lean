module

public import XXZ.DecayOdd
public import XXZ.DecaySquare
public import XXZ.DecayWalk

/-!
# A one-sixth power estimate on odd axial correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


theorem long_bound (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (L : ℕ) (j : Fin ((L+3)^3) ↪ Cell) :
    Real.sqrt (L+3:ℝ) * (∑ i, k ω (j i)) ≤ 4 * (L+3:ℝ)^3 := by
  let N : ℝ := (L:ℝ)+3
  have hn : 0 < N := by unfold N; positivity
  have he : Real.sqrt (((L+3)^3 : ℕ) : ℝ) = N * Real.sqrt N := by
    push_cast
    rw [show (L+3:ℝ)^3 = N^2*N by unfold N; ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn.le]
  have hd : Instrument.Bound (k ω) (budget t K) := gradient hr hk hw
  have hh (v : Site L) : Real.sqrt N * (∑ i, k ω (j i)) ≤
      Real.sqrt N * (∑ i, k ω (j i + liftSite L v)) + 2*N^3 := by
    have hl := long_square hd (budget_le hr) j L v
    rw [he] at hl
    have hv := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg N)
    change Real.sqrt N * _ ≤ Real.sqrt N * (_ + 2*N*(N*Real.sqrt N)) at hv
    rw [mul_add, show Real.sqrt N * (2*N*(N*Real.sqrt N)) = 2*N^3 by
      rw [show Real.sqrt N * (2*N*(N*Real.sqrt N)) = 2*N^2*(Real.sqrt N)^2 by ring,
        Real.sq_sqrt hn.le]; ring] at hv
    exact hv
  have hb := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,sum_comm] at hb
  have hc := sum_le_sum (s := univ) (fun i _ => square_point hr hk hw hm L (j i))
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  push_cast at hc
  change volume L * _ ≤ _ + volume L * _ at hb
  apply le_of_mul_le_mul_left _ (volume_pos L)
  unfold N at hb
  linarith only [hb,hc]

theorem axial (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (b : Bool) (ht : Antitone (axis ω b)) (L : ℕ)
    (hn : (L+3)^3 ≤ n) : Real.sqrt (L+3:ℝ) * axis ω b n ≤ 4 := by
  let j : Fin ((L+3)^3) ↪ Cell :=
    ⟨fun i => row b (-(2*(i.val:ℤ)+1)) 0,fun _ _ h => Fin.ext (row_injective b h)⟩
  have he : ∑ _i : Fin ((L+3)^3), axis ω b n ≤ ∑ i, k ω (j i) :=
    sum_le_sum fun i _ => ht (i.isLt.le.trans hn)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  push_cast at he
  have hv := (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (L+3:ℝ))).trans
    (long_bound hr hk hw hm L j)
  apply le_of_mul_le_mul_right _ (show 0 < (L+3:ℝ)^3 by positivity)
  linarith only [hv]

end XY.Square.Decay
