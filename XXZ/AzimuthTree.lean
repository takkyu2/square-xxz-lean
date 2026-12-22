module

public import XXZ.AzimuthPiece
public import XXZ.AzimuthGauge

/-!
# Commutator estimates for shallow expressions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

theorem Piece.left (ha : Piece S₀ n A) (hc : 0 ≤ C) (h : ∀ B, S₀ B → ‖adOp B H‖ ≤ C) :
    ‖adOp A H‖ ≤ 4^n*C := by
  induction ha with
  | atom hb => exact (h _ hb).trans (le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num)))
  | one => simp [adOp]; positivity
  | @plus B D m c h₀ _ _ ih₁ ih₂ =>
    rw [linear_ad,smul_ad,pow_succ]
    apply (norm_add_le ..).trans
    rw [norm_smul]
    have hs := (mul_le_of_le_one_left (norm_nonneg _) h₀).trans ih₂
    linarith [show 0 ≤ (4:ℝ)^m*C by positivity]
  | prod ha hb _ _ ih₁ ih₂ =>
    rw [product_ad,pow_succ]
    exact (norm_add_le ..).trans ((add_le_add (Kick.prod ih₁ hb)
      (Kick.prod ha ih₂)).trans_eq (by ring))

theorem Piece.right (ha : Piece S₀ n A) (hc : 0 ≤ C) (h : ∀ B, S₀ B → ‖adOp H B‖ ≤ C) :
    ‖adOp H A‖ ≤ 4^n*C := by
  rw [ad_swap,norm_neg]
  exact ha.left hc fun B hb => by rw [ad_swap,norm_neg]; exact h B hb

structure System (S : Op X → Prop) (H : Op X) (C δ : ℝ) : Prop where
  adj : ∀ A, S A → S Aᴴ
  size : 0 ≤ C
  scale : 0 ≤ δ
  first : ∀ A, S A → ‖adOp A H‖ ≤ C
  pair : ∀ A B, S A → S B → ‖adOp A B‖ ≤ δ
  second : ∀ A B, S A → S B → ‖adOp A (adOp B H)‖ ≤ δ*C

theorem System.comm (d : System S₀ H C δ) (ha : Piece S₀ n A) (hb : Piece S₀ m B) :
    ‖adOp A B‖ ≤ 4^n*(4^m*δ) :=
  ha.left (mul_nonneg (by positivity) d.scale)
    fun _ ha => hb.right d.scale fun _ hb => d.pair _ _ ha hb

theorem System.raw (d : System S₀ H C δ) (ha : S₀ A) (hb : Piece S₀ m B) :
    ‖adOp A (adOp B H)‖ ≤ 16^m*(δ*C) := by
  have hd := d.scale
  have hc := d.size
  have hl := mul_nonneg hd hc
  induction hb with
  | atom h => exact (d.second _ _ ha h).trans (le_mul_of_one_le_left hl (one_le_pow₀ (by norm_num)))
  | one => simp [adOp]; positivity
  | @plus B D m c h₀ _ _ ih₁ ih₂ =>
    rw [linear_ad,smul_ad,ad_linear,ad_smul,pow_succ]
    apply (norm_add_le ..).trans
    rw [norm_smul]
    have hs := (mul_le_of_le_one_left (norm_nonneg _) h₀).trans ih₂
    linarith [show 0 ≤ (16:ℝ)^m*(δ*C) by positivity]
  | @prod B D m ha₁ hb₁ ha₂ hb₂ ih₁ ih₂ =>
    rw [product_ad,ad_linear,ad_product,ad_product,pow_succ]
    have h₁ := ha₂.right hd (fun _ hb => d.pair _ _ ha hb)
    have h₂ := hb₂.right hd (fun _ hb => d.pair _ _ ha hb)
    have h₃ := ha₂.left hc d.first
    have h₄ := hb₂.left hc d.first
    refine (norm_add_le ..).trans ((add_le_add
      ((norm_add_le ..).trans (add_le_add (Kick.prod ih₁ hb₁) (Kick.prod h₃ h₂)))
      ((norm_add_le ..).trans (add_le_add (Kick.prod h₁ h₄) (Kick.prod ha₁ ih₂)))).trans ?_)
    rw [show (16:ℝ)^m = (4:ℝ)^m*4^m by rw [← mul_pow]; norm_num]
    linarith [show 0 ≤ (4:ℝ)^m*4^m*(δ*C) by positivity]

theorem System.cost (d : System S₀ H C δ) (hv : Strand.Base H v) (ha : Piece S₀ n A) :
    (ev (A *ᵥ v) H).re ≤ 2^(6*n)*δ*C := by
  apply (hv.cost _).trans
  apply (Response.val_bound ..).trans
  rw [hv.unit,mul_one]
  have hc := d.size
  have hd := d.scale
  apply ((ha.star d.adj).left (show 0 ≤ (16:ℝ)^n*(δ*C) by positivity)
    (fun _ h => d.raw h ha)).trans_eq
  rw [pow_mul,← mul_assoc,← mul_pow]
  ring

end XY.Square.Azimuth
