module

public import XXZ.TileQuiet

/-!
# Nested length scales and eventual room for the short exchange paths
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

theorem absorb (C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k ≤ (2:ℝ)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ)<2 by norm_num)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  simpa only [← mul_div_assoc,div_le_one (by positivity : (0:ℝ)<2^n)] using hn.le

theorem absorb_nat (c k : ℕ) : ∀ᶠ n : ℕ in atTop, c*n^k ≤ 2^n := by
  filter_upwards [absorb c k] with n hn
  exact_mod_cast hn

theorem log_diverges : Tendsto (Nat.log 4) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (4^k)] with n hn
  simpa only [Nat.log_pow (by decide : 1<4)] using Nat.log_mono_right (b:=4) hn

def stride (l : ℕ) := 2^l*l^2
def hops (l : ℕ) := 4*stride l
def region (l k : ℕ) := stride l * units fan k

structure Level (m l k : ℕ) : Prop where
  high : 32 ≤ l
  scale : 8192*l^3 ≤ 2^l
  low : 4^l ≤ m
  top : m < 4^(l+1)
  floor : 32*m ≤ power k
  roof : 2*power k ≤ 96*m+128

theorem levels : ∀ᶠ m : ℕ in atTop, ∃ k, Level m (Nat.log 4 m) k := by
  filter_upwards [log_diverges.eventually (eventually_ge_atTop 32),
    log_diverges.eventually (absorb_nat 8192 3),eventually_gt_atTop 0] with m hl hs hm
  obtain ⟨k,h₁,h₂,_⟩ := cover (32*m)
  exact ⟨k,hl,hs,Nat.pow_log_le_self 4 hm.ne',Nat.lt_pow_succ_log_self (by decide) m,h₁,by omega⟩

theorem Level.pos (h : Level m l k) : 0 < l := lt_of_lt_of_le (by decide) h.high

theorem Level.gaps (h : Level m l k) : 1024*l*hops l ≤ m := by
  apply le_trans _ h.low
  rw [show 4^l = 2^l*2^l by rw [← mul_pow]; rfl]
  apply le_trans _ (Nat.mul_le_mul_right (2^l) h.scale)
  unfold hops stride
  nlinarith [show 0 ≤ 2^l*l^3 from by omega]

theorem Level.large (h : Level m l k) : 1024*l ≤ m :=
  le_trans (Nat.le_mul_of_pos_right _ (by have := h.pos; unfold hops stride; positivity)) h.gaps

theorem Level.budget (h : Level m l k) : 1000 ≤ m := by
  have := h.large
  have := h.high
  omega

theorem Level.disp (h : Level m l k) : 2^(32*m) ≤ region l k ∧ region l k ≤ 2^(50*m) := by
  have hd : 1 ≤ stride l := by have := h.pos; unfold stride; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : stride l ≤ 2^(3*l) := by
    rw [stride,show 3*l=l+l*2 by omega,pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _)
  rw [region,heights]
  refine ⟨(Nat.pow_le_pow_right (by decide) h.floor).trans (Nat.le_mul_of_pos_left _ hd),
    (Nat.mul_le_mul_right _ he).trans ?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.roof; have := h.large; have := h.budget; omega)

theorem Level.length (h : Level m l k) : walkCost fan k + 2 ≤ 2^(52*m) := by
  have ht : 3*k + power k + 1 ≤ 52*m := by
    have := height_slope k
    have := h.roof
    have := h.budget
    omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide) ht)
  rw [pow_succ]
  have := route k
  omega

end XY.Square.Tile
