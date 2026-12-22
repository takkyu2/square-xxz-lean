module

public import XXZ.RippleMatch
public import XXZ.ReachPowers
public import XXZ.BeaconDecay

/-!
# From ordered phase decay to displacement tests valid on every fixed patch
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Selection Pulse.Iso Rill
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Expansion.Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}
variable {b : ℕ → ProbeBox t K μ} {ω : State} {W : ℕ → ℕ} {a : ℝ}

theorem repay (hk : 2 ≤ k) (hj : (2:ℝ)^n ≤ Beacon.threshold (k+1))
    (h : (8192:ℝ)^8 * (k:ℝ)^80 ≤ 2^k) : Beacon.rate k * (n:ℝ)^8 ≤ 1 := by
  have h₀ : n ≤ 8*(k+1)^10 :=
    (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hj
  have h₁ : (n:ℝ) ≤ 8192*(k:ℝ)^10 := by
    have he : n ≤ 8*(2*k)^10 :=
      h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [mul_pow,← mul_assoc] at he
    exact_mod_cast he
  have h₂ : 32*k ≤ k^6 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_left hk 5)
  have hv : (n:ℝ)^8 ≤ 2^k := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 8).trans
    rw [mul_pow,← pow_mul]; exact h
  rw [Beacon.rate,Weave.down,inv_mul_le_iff₀ (by positivity),mul_one]
  exact hv.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem tail (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ) :
    ∃ C : ℝ, 0 < C ∧ Reach.Tail C ω := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp (((Beacon.spatial hp hw hm).and
    (Tile.absorb ((8192:ℝ)^8) 80)).and (eventually_ge_atTop 2))
  let C := XY.Square.Near.price t K μ (106/M t K μ)
  have hc : 0 < C := by
    have hm : 0 < M t K μ := hp.2
    have h₁ := XY.Square.Near.positive t K μ
    unfold C XY.Square.Near.price
    positivity
  refine ⟨C+4*(↑(8*l^10:ℕ):ℝ)^8,by positivity,?_⟩
  intro j hj x hx
  rw [Reach.width,le_div_iff₀ (by positivity)]
  have hz : (2:ℝ)^j ≤ ‖x‖ := by rw [Reach.span_norm]; exact_mod_cast hx
  rcases le_total ‖x‖ (Beacon.threshold l) with hu|hu
  · have hh : j ≤ 8*l^10 := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hz.trans hu)
    have hb : ‖spatialW ω x‖ ≤ 4 :=
      Decay.four (hw.1.1.bound _) (hw.1.1.bound _) (hw.1.1.bound _) (hw.1.1.bound _)
    exact (mul_le_mul ((Complex.re_le_norm _).trans hb)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hh) 8) (by positivity) (by norm_num)).trans
      (le_add_of_nonneg_left hc.le)
  obtain ⟨k,hk,h₁,h₂⟩ := Beacon.select hu
  obtain ⟨⟨he,ha⟩,hb⟩ := hl k hk
  have hd : (spatialW ω x).re ≤ C * Beacon.rate k := (Complex.re_le_norm _).trans (he x h₁)
  apply (mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (j:ℝ)^8)).trans
  rw [mul_assoc]
  exact (mul_le_of_le_one_right hc.le (repay hb (hz.trans h₂) ha)).trans
    (le_add_of_nonneg_right (by positivity))

end XY.Square.Ripple
