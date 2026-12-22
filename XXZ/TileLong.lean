module

public import XXZ.TileRoot

/-!
# Uniform logarithmic moment estimate for every pair in a dyadic square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}
  {d l w R : ℕ} {C : ℝ}

structure ReadyAt (δ C D : ℝ) (l : ℕ) : Prop where
  short : δ⁻¹ ≤ 2^l
  swap : D ≤ 2^l
  rows : 16*↑(l^2:ℕ)*C ≤ (l:ℝ)^4
  count : (↑(512*l:ℕ):ℝ)+513 ≤ (8*δ)^2/24*↑(l^2:ℕ)

theorem ready_at (hd : 0 < δ) (C D : ℝ) :
    ∀ᶠ l : ℕ in atTop, ReadyAt δ C D l := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he : 0 < (8*δ)^2/24 := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop δ⁻¹),ht.eventually (eventually_ge_atTop D),
    hn.eventually (eventually_ge_atTop 1),hn.eventually (eventually_ge_atTop (16*C)),
    hn.eventually (eventually_ge_atTop (1025 / ((8*δ)^2/24)))] with l ha hb hl hc hh
  refine ⟨ha,hb,?_,?_⟩
  · push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (hc.trans (show (l:ℝ) ≤ (l:ℝ)^2 by nlinarith))
      (sq_nonneg (l:ℝ))]
  · push_cast
    rw [div_le_iff₀' he] at hh
    linarith only [hl,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) l)]

theorem Quiet.restrict (h : Quiet ψ δ C w) (hw : d ≤ w) : Quiet ψ δ C d :=
  ⟨h.mag,h.diag,fun j hj x y hx hy =>
    h.spatial j hj x y ⟨hx.1.trans_le hw,hx.2.trans_le hw⟩ ⟨hy.1.trans_le hw,hy.2.trans_le hw⟩⟩

def exponent (d l : ℕ) : ℕ := 8+2*((l+1)*(d*2))

theorem budget_at (hd : 0 < δ) (d : ℕ) :
    ∀ᶠ l : ℕ in atTop, exponent d l ≤ 4^l ∧
      (exponent d l:ℝ)+513 ≤ (8*δ)^2/24*↑(l^2:ℕ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he : 0 < (8*δ)^2/24 := by positivity
  filter_upwards [eventually_ge_atTop (521+8*d),
    hn.eventually (eventually_ge_atTop ((521+8*d) / ((8*δ)^2/24)))] with l ha hb
  have hl : 1 ≤ l := by omega
  have ht : exponent d l+513 ≤ (521+8*d)*l := by
    unfold exponent
    nlinarith only [hl,Nat.mul_le_mul_left d hl]
  constructor
  · have hh : l^2 ≤ 4^l := by
      rw [show (4:ℕ) = 2^2 by decide,← pow_mul,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left ((Nat.le_succ l).trans (binary l)) _
    apply le_trans _ hh
    nlinarith only [ht,Nat.mul_le_mul_right l ha]
  · rw [div_le_iff₀' he] at hb
    have ht' : (exponent d l:ℝ)+513 ≤ (521+8*d)*(l:ℝ) := by exact_mod_cast ht
    rw [Nat.cast_pow,sq (l:ℝ),← mul_assoc]
    exact ht'.trans (mul_le_mul_of_nonneg_right hb (by positivity))

def Light (ψ : Wave (Site L)) (t K μ h E : ℝ) (d m : ℕ) :=
  ∀ w : Wave (Site L), mass w ≤ 1 →
    (ev w (gapOp t K μ h E L)).re ≤ t*((2:ℝ)^(60*m))⁻¹ →
    ∀ x y, Grid (2^(32*m)) x → Grid (2^(32*m)) y →
    ‖br w (SwapTail.current (atSite L x) (atSite L y) *ᵥ ψ)‖ ≤ ((m:ℝ)^d)⁻¹

theorem Quiet.light {D : ℝ} (hq : Quiet ψ δ C (2^(50*m)))
    (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hb : 32*Expansion.B t K μ ≤ D*t) (hs : Level m l k) (hr : ReadyAt δ C D l)
    (hz : exponent d l ≤ 4^l) (hw' : (exponent d l:ℝ)+513 ≤ (8*δ)^2/24*↑(l^2:ℕ))
    (hw : 2^(50*m) ≤ L) : Light ψ t K μ h E d m := by
  have hi : 0 < 2^l := by positivity
  have hn : 0 < l^2 := by have := hs.pos; positivity
  have hd₁ := Expansion.B_pos t K μ
  have hg₁ := hb.trans (mul_le_mul_of_nonneg_right hr.swap ht.le)
  have ha : 1 ≤ multiplier l := one_le_pow₀ (by norm_num)
  have hu : 0 < cutoff m := by unfold cutoff; have := hs.budget; omega
  have hco := control ht hh hh' hg hu ha (hs.mode ht (by positivity) hg₁)
  have hp := hs.prob ht (by positivity) hg₁
  have hv := (hq.restrict hs.disp.2).plan hs.pos (hs.disp.2.trans hw) hc hr.rows hn
  intro w hm he x y hx hy
  have grow (x) (hx : Grid (2^(32*m)) x) : Grid (region l k) x :=
    ⟨hx.1.trans_le hs.disp.1,hx.2.trans_le hs.disp.1⟩
  obtain ⟨i,hx,h₁⟩ := cloud_end L hi hn (grow x hx)
  obtain ⟨j,hy,h₂⟩ := cloud_end L hi hn (grow y hy)
  have ht₁ := hv.transfer ht hk hh hg hd hd' wide (fun _ => inside_zero.mp) hx hy
    (cloud_mesh _ _ _ hi) h₁ h₂ hco hm
  exact ht₁.trans (hs.root (hz.trans hs.low) (le_refl (exponent d l)) ht (by unfold wireCost stepCost; positivity)
    (hs.wire hd hr.short) (hs.mist (hz.trans hs.low) hd hr.short hco.nonneg hp hw' L) he)

theorem light_scales (d : ℕ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C) (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ {L : ℕ} {ψ : Wave (Site L)} {t K μ h E : ℝ},
    Quiet ψ δ C (2^(50*m)) → 0 < t → |K| ≤ 2*t → 0 < h → h ≤ 1 →
    FieldGround t K μ h E L ψ → 32*Expansion.B t K μ ≤ D*t →
    2^(50*m) ≤ L → Light ψ t K μ h E d m := by
  filter_upwards [levels,log_diverges.eventually (ready_at hd C D),
    log_diverges.eventually (budget_at hd d)] with m hm hr hv
  obtain ⟨k,hs⟩ := hm
  exact fun hq ht hk hh hh' hg hb hw => hq.light ht hk hh hh' hg hd hd' hc hb hs hr hv.1 hv.2 hw

end XY.Square.Tile
