module

public import XXZ.BeaconTop

/-!
# From phase error to the perpendicular fluctuation of a square average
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

theorem reverse_len (U : Op X) (v : Wave X) :
    len ((1-U) *ᵥ v) = len ((U-1) *ᵥ v) := by
  rw [← neg_sub,neg_mulVec,len_neg]

theorem backward (hu : ‖U‖ ≤ 1) (hv : mass v = 1) :
    len ((1-Uᴴ) *ᵥ v)^2 ≤ 2*len ((U-1) *ᵥ v) := by
  have ht := minus_dir (Cloud.adj_le hu) ((norm_one (α:=Op X)).le) hv
  rwa [conjTranspose_conjTranspose,mul_one,reverse_len,← reverse_len Uᴴ] at ht

theorem perpendicular (ha : ‖A‖ ≤ 1) (hv : mass v = 1) (n : ℕ) :
    len ((A-Aᴴ) *ᵥ v) ≤ √(2*len ((Azimuth.unit A n-1) *ᵥ v)) +
      len ((Azimuth.unit A n-1) *ᵥ v) + ‖adOp A (Azimuth.unit A n)ᴴ‖ := by
  let U := Azimuth.unit A n
  have he : A-Aᴴ = A*(1-Uᴴ) - Aᴴ*(1-U) + adOp A Uᴴ := by
    rw [adOp,Matrix.mul_sub,Matrix.mul_sub,mul_one,mul_one,show Uᴴ*A = Aᴴ*U from abs_adj ..]
    abel
  have hh := Real.le_sqrt_of_sq_le (backward (unit_le ha n) hv)
  rw [he,add_mulVec,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  exact (len_add ..).trans (add_le_add ((len_sub ..).trans (add_le_add
    ((len_contract ha _).trans hh) ((len_contract (Cloud.adj_le ha) _).trans_eq (reverse_len ..))))
    ((len_op ..).trans_eq (by rw [len_unit hv,mul_one])))

theorem commute (d : Big k) (hL : Azimuth.size k ≤ L) :
    ‖adOp (wide L (Azimuth.size k) false) (direction L k)ᴴ‖ ≤ tail k := by
  have hA := many_wide d.two le_rfl hL
  have hn := sample_rules (down_pos (2*k^10-1)).le (by norm_num : |(0:ℝ)| ≤ 1) (1,0,0) 0 L
  have hh := hn.comm (Piece.atom (n:=0) hA) ((units hn.adj hA hA.le (k^6)).star hn.adj)
  rw [pow_zero,one_mul,show (4:ℝ) = 2^2 by norm_num,← pow_mul] at hh
  have h₀ := d.high
  have h₁ := d.thin
  have h₂ := d.larger
  have h₃ := d.many
  exact hh.trans (spend le_rfl (by omega))

def skewWidth (g : Box t K μ) (k : ℕ) :=
  len ((wide g.L (Azimuth.size k) false - wide g.L (Azimuth.size k) true) *ᵥ g.v)

def rate (k : ℕ) := down (k^6/32)

theorem width (hp : (t,K,μ) ∈ Drive.regular) (hw : Minimizes t K μ ω) (hm : transverse ω = M t K μ)
    (σ : Series t K μ ω) :
    ∀ᶠ k in atTop, ∀ᶠ i in atTop, skewWidth (σ.p i) k ≤ 12*rate k := by
  filter_upwards [big,phase hp hw hm σ] with k hd hh
  filter_upwards [hh,σ.grows.eventually (eventually_ge_atTop (Azimuth.size k))] with i hi hl
  have hu := perpendicular (wide_norm (σ.p i).L (Azimuth.size k) false) (σ.p i).unit (k^6)
  rw [Tower.wide_adj] at hu
  have h₁ : tail k ≤ rate k ^ 2 := by rw [rate,down_pow]; exact down_mono (by omega)
  have h₂ : tail k ≤ rate k := down_mono (by omega)
  have h₃ : √(2*defect (σ.p i) k) ≤ 4*rate k := by
    have hr : 0 < rate k := down_pos _
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hi,h₁,sq_nonneg (rate k)]⟩
  apply hu.trans
  change √(2*defect (σ.p i) k) + defect (σ.p i) k +
    ‖adOp (wide (σ.p i).L (Azimuth.size k) false) (direction (σ.p i).L k)ᴴ‖ ≤ _
  linarith only [h₃,hi,h₂,commute hd hl]

end XY.Square.Beacon
