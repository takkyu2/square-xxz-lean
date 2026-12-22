module

public import XXZ.BeaconRead
public import XXZ.BeaconWitness

/-!
# Neutral comparison in every translation-invariant ground state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

theorem compare (hp : p ∈ Drive.regular) :
    ∀ᶠ k in atTop, ∀ᶠ q in 𝓝 p, q ∈ Drive.qualified → ∀ ω,
      Minimizes q.1 q.2.1 q.2.2 ω → distance q ω k ≤ 2*tail k := by
  filter_upwards [estimate hp] with k hk
  filter_upwards [hk] with q hq hz ω hw
  have ht := hz.1
  obtain ⟨η,hη,σ,hs⟩ := witness (Test:=fun L _ _ ψ =>
    len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 2*tail k) ht (hq (Drive.zone_of hz))
  rw [distance_same (Drive.agree_of hz) hw hη]
  apply le_of_tendsto' (distance_read hη σ k)
  intro i
  obtain ⟨E,-,-,he⟩ := hs i
  exact he

theorem fixed (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (σ : Series t K μ ω) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      len ((direction (σ.p i).L k - direction (σ.p i).L (k+1)) *ᵥ (σ.p i).v) ≤ 3*tail k := by
  filter_upwards [compare hp] with k hk
  have h := hk.self_of_nhds hp.1 ω hw
  exact (distance_read hw σ k).eventually (ge_mem_nhds
    (by linarith only [h,show 0 < tail k from down_pos _]))

theorem tail_fast (hk : 2 ≤ k) : 2*tail (k+1) ≤ tail k := by
  have h₁ : 32 ≤ k^5 := Nat.pow_le_pow_left hk 5
  have h₂ : k^6 + 16 ≤ (k+1)^6 := by
    have h := Nat.mul_le_mul_right (k+1) (Nat.pow_le_pow_left (Nat.le_succ k) 5)
    rw [← pow_succ] at h
    rw [Nat.mul_add,Nat.mul_one] at h
    change k^5*k+k^5 ≤ (k+1)^6 at h
    rw [pow_succ k]
    omega
  exact spend (n:=1) (by norm_num) (by omega)

theorem telescope (hk : 2 ≤ k) (hm : k ≤ m)
    (hg : ∀ l, k ≤ l → l < m → len ((direction L l-direction L (l+1)) *ᵥ ψ) ≤ 3*tail l) :
    len ((direction L k-direction L m) *ᵥ ψ) + 6*tail m ≤ 6*tail k := by
  induction m,hm using Nat.le_induction with
  | base => rw [sub_self,zero_mulVec,len_zero,zero_add]
  | succ m hm ih =>
    have hh := ih fun l hl hl' => hg l hl (by omega)
    have hx := len_add ((direction L k-direction L m) *ᵥ ψ)
      ((direction L m-direction L (m+1)) *ᵥ ψ)
    rw [← add_mulVec,sub_add_sub_cancel] at hx
    linarith only [hh,hx,hg m hm (Nat.lt_succ_self _),tail_fast (hk.trans hm)]

end XY.Square.Beacon
