module

public import XXZ.BootSum
public import XXZ.BootSteps

/-!
# Termination at the source gap and a backward induction for the windows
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

theorem Data.last (h : Data D δ N q) (hs : GoodScale D δ C A k N) :
    √(mass (wind q N)) ≤ 1/(N:ℝ)^(k+1) := by
  have hn : 0 < N := by have := hs.large; omega
  have hp : 0 < q.h := q.field
  have hv : (2:ℝ)^(63*N) ≤ (block q.L N).card := by
    exact_mod_cast size hn (h.window le_rfl)
  have hz : 0 < ((block q.L N).card:ℝ) := (by positivity : (0:ℝ) < 2^(63*N)).trans_le hv
  obtain ⟨E,_,hg⟩ := h.pure
  have hu : 16*Near.magnitude t K μ ≤ 2^N :=
    (show 16*Near.magnitude t K μ ≤ D by linarith only [h.pars.energy]).trans hs.room
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*q.h by positivity)
  apply (trial_final hg h.pars.zone hp h.bound q.real (block q.L N)).trans
  rw [div_pow,← pow_mul,one_pow,← mul_div_assoc,div_le_div_iff₀ hz (by positivity)]
  have ha : (2:ℝ)^(3*N) ≤ (block q.L N).card :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 3*N ≤ 63*N)).trans hv
  have h₁ := mul_le_mul hu hs.logcost (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h.floor (show 0 ≤ (2:ℝ)^N * 2^N by positivity)
  rw [show 3*N=N+N+N by omega,pow_add,pow_add] at ha
  norm_num
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha hp.le,mul_pos hp hz]

theorem Data.sum (h : Data D δ N q) (hq : Tile.Quiet q.v δ C (pad N))
    (ha : Shape q.v A (k*2) (pad N))
    (hk : 4 ≤ k) (hc : 0 ≤ A) (hd : 0 < δ) {B : ℝ} (hb : 1 ≤ B) (hB : 2+16*(A+1)^3 ≤ 8*δ*B^2)
    (hn : n ≤ N) (hs : ∀ m, n ≤ m → GoodScale D δ C A k m) :
    √(mass (wind q n)) ≤ 2*B/(n:ℝ)^(k+1) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    exact (h.last (hs _ le_rfl)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  | of_succ n hn ih =>
    have he := hs n le_rfl
    have hp : 0 < n := by have := he.large; omega
    have hl := h.diff hq ha he hn hc
    have hu := step_decay hk hc hp hd hb hB hl
    apply (norm_dif _ (wind q (n+1))).trans
    exact (add_le_add (ih (fun m hm => hs m (by omega))) hu).trans (telescope hp (by linarith))

end XY.Square.Bootstrap
