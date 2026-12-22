module

public import XXZ.PivotBundle

/-!
# Absolute trial excess in the full unrestricted Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

theorem member (hk : 2 ≤ k) (hl : Azimuth.size k ≤ L) (d : ℕ) :
    Piece (Many (mesh k)) (4*k^6+d) (direction L k ^ d) := by
  have ha := many_wide hk le_rfl hl
  have hu : Piece (Many (mesh k)) (4*k^6) (direction L k) :=
    units (fun _ hb => hb.adj) ha ha.le _
  induction d with
  | zero => rw [pow_zero]; exact .one _
  | succ d ih =>
    rw [pow_succ]
    exact .prod ((degree ..).trans (by norm_num)) ((direction_le ..).trans (by norm_num))
      ih (hu.inc (Nat.le_add_right _ d))

theorem ground_base (hg : Ground q.1 q.2.1 q.2.2 L ψ) :
    Strand.Base (Faint.free q L) ψ := by
  have he : Pin.bottom q L = energy q.1 q.2.1 q.2.2 L ψ :=
    le_antisymm ((Pin.ground q L).2 _ hg.1) (hg.2 _ (Pin.ground q L).1)
  rw [Faint.free,he]
  exact ⟨hg.1,gap_hermitian ..,hg.toField.zero,hg.toField.lower⟩

theorem bundle_bound (hg : Ground q.1 q.2.1 q.2.2 L ψ) (hk : 2 ≤ k)
    (hl : Azimuth.size k ≤ L) (hd : d ≤ n) :
    Faint.cost q (bundle ψ k d) ≤ 2^(2*d)*(2^(6*(4*k^6+n))*mesh k*Cloud.fee q) := by
  have h₀ : 0 ≤ mesh k := (down_pos _).le
  have hs := sample_rules h₀ (by simp : |(0:ℝ)| ≤ 1) q (Pin.bottom q L) L
  let C := 2^(6*(4*k^6+n))*mesh k*Cloud.fee q
  have hc : 0 ≤ C := by have := Cloud.fee_pos q; unfold C; positivity
  have hh (i) (hi : i ≤ n) : Faint.cost q (run ψ k i) ≤ C :=
    hs.cost (ground_base hg) ((member hk hl i).inc (Nat.add_le_add_left hi _))
  change _ ≤ 2^(2*d)*C
  induction d with
  | zero =>
    simpa only [bundle,zero_add,sum_range_one,mul_zero,pow_zero,one_mul] using hh 0 hd
  | succ d ih =>
    rw [show bundle ψ k (d+1) = bundle ψ k d + run ψ k (d+1) from sum_range_succ ..]
    apply (Faint.cost_add ..).trans
    rw [Nat.mul_succ,pow_add]
    linarith only [ih (by omega),hh _ hd,le_mul_of_one_le_left hc
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=2*d))]

theorem affordable (hk : Big k) (hd : d ≤ k) (hl : Azimuth.size k ≤ L)
    (hf : Cloud.fee q ≤ 2^k) (hg : Ground q.1 q.2.1 q.2.2 L ψ) :
    Faint.cost q (bundle ψ k d) ≤ focus k^2 := by
  apply (bundle_bound hg hk.two hl hd).trans
  rw [focus,down_pow,mul_right_comm _ _ (Cloud.fee q),← mul_assoc,← mul_assoc,
    mul_right_comm _ _ (Cloud.fee q)]
  have h₁ := hk.thin
  have h₂ := hk.many
  have h₃ := hk.larger
  have h₄ := hk.high
  apply spend (n:=2*d+k+6*(4*k^6+k)) _ (by omega)
  rw [pow_add,pow_add (2:ℝ) (2*d)]
  gcongr

end XY.Square.Pivot
