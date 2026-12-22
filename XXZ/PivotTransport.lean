module

public import XXZ.PivotPolarized

/-!
# Transport of fixed powers between consecutive windows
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

theorem chain (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hv : mass v = 1)
    (he : len ((A-B) *ᵥ v) ≤ 3*ε) (hh : ∀ i < n, ‖adOp B (A^i)‖ ≤ ε) :
    len (A^n *ᵥ v - B^n *ᵥ v) ≤ (n:ℝ)*(4*ε) := by
  induction n with
  | zero => simp [len_zero]
  | succ n ih =>
    have h : A^(n+1) - B^(n+1) = A^n*(A-B) + B*(A^n-B^n) - adOp B (A^n) := by
      rw [pow_succ,pow_succ' B,adOp]; noncomm_ring
    have h₁ : ‖A^n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ha)
    have h₂ := len_mul (hh n (Nat.lt_succ_self _)) (len_unit hv).le
    rw [← sub_mulVec,h,sub_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec (A^n) (B^n),sub_eq_add_neg]
    apply (len_add ..).trans
    rw [len_neg,Nat.cast_succ]
    have h₃ := len_add (A^n *ᵥ ((A-B) *ᵥ v)) (B *ᵥ (A^n *ᵥ v - B^n *ᵥ v))
    linarith only [h₂,h₃,(len_contract h₁ _).trans he,(len_contract hb _).trans
      (ih fun i hi => hh i (by omega))]

theorem relative (hk : Big k) (hl : Azimuth.size (k+1) ≤ L) (hi : i ≤ k) :
    ‖adOp (direction L (k+1)) (direction L k ^ i)‖ ≤ tail k := by
  have hs := sample_rules (show 0 ≤ mesh k from (down_pos _).le)
    (by simp : |(0:ℝ)| ≤ 1) (1,0,0) 0 L
  have hu := many_wide hk.two (Nat.le_succ k) hl
  have hp : Piece (Many (mesh k)) (4*(k+1)^6) (direction L (k+1)) :=
    units hs.adj hu hu.le _
  apply (hs.comm hp (member hk.two ((size_mono (Nat.le_succ k)).trans hl) i)).trans
  rw [← mul_assoc,← pow_add,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  have h₁ := hk.thin
  have h₂ := hk.many
  have h₃ := hk.larger
  have h₄ := hk.high
  exact spend le_rfl (by omega)

theorem transport (hk : Big k) (hl : Azimuth.size (k+1) ≤ L) (hi : i ≤ k)
    (hv : mass ψ = 1) (he : len ((direction L k-direction L (k+1)) *ᵥ ψ) ≤ 3*tail k) :
    len (run ψ k i - run ψ (k+1) i) ≤ (i:ℝ)*(4*tail k) :=
  chain (direction_le ..) (direction_le ..) hv he fun _ h => relative hk hl (h.le.trans hi)

end XY.Square.Pivot
