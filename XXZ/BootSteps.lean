module

public import XXZ.BootControl

/-!
# Both dyadic test waves lie below the long-current energy cutoff
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ} {k : ℕ}

def wind (q : Box t K μ) (m : ℕ) := trial q.v (block q.L m)

theorem efficient {a b : ℝ} (hd : D ≤ (2:ℝ)^n) (ht : 0 < t)
    (hn : 30 ≤ n) (hc : a ≤ D*t) (hb : (2:ℝ)^(63*n) ≤ b) :
    a/b ≤ t*((2:ℝ)^(60*(n+1)))⁻¹ := by
  have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
  apply (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hd ht.le))
    (by positivity : 0 ≤ (2:ℝ)^(60*(n+1)))).trans
  rw [mul_comm _ t,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : n+60*(n+1) ≤ 63*n)).trans hb) ht.le

theorem restrict {w : Wave (Site L)} (hm : m ≤ n)
    (hh : Three.Test ψ w r (Tile.patch L (edge n)) (Tile.patch L (edge n))) :
    Three.Test ψ w r (block L m) (block L n) :=
  fun i hi j hj => hh i (contained L hm hi) j (contained L (n:=n) le_rfl hj)

theorem Data.wind_test (h : Data D δ N q) (hq : Tile.Quiet q.v δ C (pad N))
    (ha : Shape q.v A (k*2) (pad N))
    (hs : GoodScale D δ C A k n) (hn : n+1 ≤ N) (hc : 0 ≤ A) (hk : n ≤ m) (hm : m ≤ n+1) :
    Three.Test q.v (wind q m) (((n+1:ℕ):ℝ)^((k+2)*2))⁻¹ (block q.L n) (block q.L (n+1)) := by
  have hp : 0 < n := by have := hs.large; omega
  have hh := (h.rows ha hs hc hp hk hm hn).mass q.real
  have hl : 0 ≤ spread A k n := by unfold spread; positivity
  have hu : mass (wind q m) ≤ 1 := hh.trans (by nlinarith [hs.small])
  have hw : (ev (wind q m) q.H).re ≤ t*((2:ℝ)^(60*(n+1)))⁻¹ := by
    obtain ⟨E,he,hg⟩ := h.pure
    rw [he]
    apply (trial_cost hg (by rw [abs_of_pos q.field]; exact h.bound) _).trans
    apply efficient hs.room h.pars.zone.pos (by have := hs.large; omega) h.pars.cost
    exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 63 hk)).trans
      (size (by omega) (h.window (hm.trans hn)))
  have ht := h.test hq hs hn hu hw
  exact restrict (Nat.le_succ n) ht

theorem Data.diff (h : Data D δ N q) (hq : Tile.Quiet q.v δ C (pad N))
    (ha : Shape q.v A (k*2) (pad N))
    (hs : GoodScale D δ C A k n) (hn : n+1 ≤ N) (hc : 0 ≤ A) :
    8*δ*mass (wind q (n+1) - wind q n) ≤
      2*(((n+1:ℕ):ℝ)^((k+2)*2))⁻¹ + 16*(spread A k n)^3 := by
  have hp : 0 < n := by have := hs.large; omega
  have h₁ := h.rows ha hs hc hp (m:=n) le_rfl (Nat.le_succ _) hn
  have h₂ := h.rows ha hs hc hp (Nat.le_succ _) le_rfl hn
  apply (mul_le_mul_of_nonneg_right h.mag (mass_nonneg _)).trans
  exact Three.difference (h.pure.law h.pars.zone) q.real (align q) h₁ h₂
    (by unfold spread; positivity) (h.wind_test hq ha hs hn hc le_rfl (Nat.le_succ _))
    (h.wind_test hq ha hs hn hc (Nat.le_succ _) le_rfl)

end XY.Square.Bootstrap
