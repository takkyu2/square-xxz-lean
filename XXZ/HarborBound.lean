module

public import XXZ.HarborWitness

/-!
# A simultaneous upper bound with a graph-dependent reserve
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

def chance (a : ℝ) (M : ℕ) := gain a^M/2

variable {f : Story L N → Mask L N} {M : ℕ}

theorem chance_pos (ha : 0 < a) (M : ℕ) : 0 < chance a M :=
  half_pos (pow_pos (gain_pos ha) M)

theorem chance_le (ha : 0 < a) (M : ℕ) : chance a M ≤ 1 := by
  unfold chance
  linarith [pow_le_one₀ (gain_pos ha).le (gain_lt a).le (n:=M)]

theorem avoid (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (ha : 0 < a) (hn : 0 ≤ s) (hz : 0 ≤ Z)
    (hw : ∑ u : Story L N, Crown.weight t K δ u ≤ Z)
    (hf : ∀ u, weak (f u)) (hp : ∀ u, fee t K δ (f u) ≤ s)
    (hh : event (Crown.weight t K δ) F ≤ Z * Real.exp (-(100*s)))
    (he : ∀ u, E u → ¬F (base f u) →
      Witness t K δ a s M (base f u) (f (Region.turns (base f u))) E) :
    event (Crown.weight t K δ) E ≤ 2 * (Z * Real.exp (-(chance a M*s))) := by
  let W := Crown.weight t K δ (L:=L) (n:=N)
  let P := fun u => E u ∧ ¬F (base f u)
  have hx (u : Story L N) : 0 ≤ W u := (Crown.weight_pos ht hk hd u).le
  have hb : event W P ≤ Z * Real.exp (-(chance a M*s)) := by
    rw [mul_comm Z,show chance a M*s = gain a^M*(s/2) by unfold chance; ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)
    apply relative (base f) _ _ (Real.exp_pos _).le hx
    rintro v ⟨u,rfl,hu,hg⟩
    have hv := he u hu hg
    simp only [base_iff hf]
    refine le_trans ?_ (hv.bound ht hk hd hs ha)
    exact event_mono hx (fun _ h => ⟨h.1,h.2.1⟩)
  have hl := (retained ht hk hd hf hp F).trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [mul_left_comm,← Real.exp_add] at hl
  rw [two_mul]
  have hy (u : Story L N) (h : E u) : P u ∨ F (base f u) := by unfold P; tauto
  refine (event_mono hx hy).trans ((event_union hx _ _).trans (add_le_add hb (hl.trans ?_)))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_right (chance_le ha M) hn])) hz

end XY.Square.Harbor
