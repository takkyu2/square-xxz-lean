module

public import XXZ.KiteLift

/-!
# Simultaneous comparison of every component with the parent
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable [NeZero n] [NeZero B] {M : Board L N}

omit [NeZero n] in
theorem swing_cost (h : Scale L N n B β d a) (hp : Sleet.Fits p n B) (b : Bit) :
    Cost (Frost.law (1/2) (1+d) β N) (Crown.moment (1/2) (1+d) 0 β L)
      (Sleet.price β L 64 (3*probe B a*B) + size p)
      (fun v => β*volume L*probe B a*spread (swing p n B b v)) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  have hy : 0 < probe B a := by have := h.low; have := NeZero.pos B; unfold probe; positivity
  have he := Sleet.reach ht hk h.heat (by norm_num : 128*(1/2:ℝ) ≤ 64)
    hy h.short p.parity h.tempo (h.test p.parity)
  have hm (x : ℕ) (i : Fin 2) : x*i.val ≤ x := by fin_cases i <;> simp
  exact throughout (fun v => cycle_nn ht hk (dtpos h.heat N).le v) (Crown.moment_pos ..).le
    hp.place (he _ _ _ (hm _ b.1) (hm _ b.2.1) (hm _ b.2.2)) 0

theorem drift (h : Scale L N n B β d a) (hp : Sleet.Fits p n B) (d' : Split p q) :
    Rare (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (rate B a) (oddity q (octant d') a) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  have hb := Sleet.blend (fun v => cycle_nn ht hk (dtpos h.heat N).le v) (swing_cost h hp)
  simp only [uniform_scale] at hb
  refine lift h (symmetric d' a) ?_
  refine (tail h hp hb (fun v hh => tilt hp d' hh)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Crown.moment_pos ..).le)
  apply neg_le_neg
  have hc : size q ≤ size p := by
    unfold size
    rw [scale_count d']
    exact_mod_cast Nat.le_mul_of_pos_left _ (by decide : 0 < 8)
  have hr : 0 ≤ rate B a := by unfold rate; positivity
  exact mul_le_mul (by linarith) hc (by unfold size; positivity) (by unfold rate; positivity)

end XY.Square.Kite
