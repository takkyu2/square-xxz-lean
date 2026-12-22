module

public import XXZ.RadiusTrial

/-!
# Uniform phase rigidity through arbitrary inverse powers of the total excess
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}

theorem testing (hp : Domain p) (m : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q L s n, Admissible p q L m s n δ →
      ∀ u : Wave (Site L), mass u = 1 → Faint.cost q u ≤ s →
      ∀ x : Site L, ∀ v : Cell, Reach.span v ≤ n →
      ‖ev u (ladder x false) - ev u (ladder (x + project L v) false)‖ < ε := by
  obtain ⟨a,ha,h₁⟩ := budget_test hp m (10/ε)
  obtain ⟨b,hb,h₂⟩ := budget_test hp m (-(10/ε))
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro q L s n h u hu hc x v hv
  have hh {r} (hr : min a b ≤ r) : Admissible p q L m s n r :=
    ⟨h.pos,h.price.trans_le hr,h.frame.relax hr h.pos le_rfl⟩
  exact moving h.frame.zone h.pos he (h₁ _ _ _ _ (hh (min_le_left ..)) v hv)
    (h₂ _ _ _ _ (hh (min_le_right ..)) v hv) u hu hc x

theorem power :
    ∀ p : Parameters, 0 < p.1 → (|p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)) →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ n : ℕ, s^(m+1)*(n+1:ℝ) < δ →
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
    ∀ L ≥ N, ∀ u : Wave (Site L), mass u = 1 →
      energy q.1 q.2.1 q.2.2 L u + boxPressure q.1 q.2.1 q.2.2 L * volume L ≤ s →
      ∀ x : Site L, ∀ v : Cell, max v.1.natAbs v.2.natAbs ≤ n →
      ‖ev u (ladder x false) - ev u (ladder (x + project L v) false)‖ < ε := by
  intro p ht hk m ε he
  rcases (show 0 ≤ magnetization p from M_nonneg ..).eq_or_lt with hz|hm
  · obtain ⟨r,N,hr,hb⟩ := Pin.supporting (p:=p) ht (show magnetization p < ε/2 by linarith)
    let η := r*(ε/2)
    have hp : 0 < η := by unfold η; positivity
    refine ⟨η^(m+1),by positivity,?_⟩
    intro s hs n hn
    have hh : s ≤ η := le_of_not_gt fun h =>
      ((budget_lower hs m n).trans_lt hn).not_ge (pow_le_pow_left₀ hp.le h.le _)
    refine ⟨r,N,hr,?_⟩
    intro q hq h₁ h₂ L hl u hu hc x v _
    have h₃ := (div_le_iff₀ hr).mpr (hc.trans (hh.trans_eq (mul_comm r _)))
    have hu' (i) : ‖ev u (ladder i false)‖ < ε/2 := by
      linarith only [hb q hq h₁ h₂ L hl u hu i,h₃]
    exact (norm_sub_le ..).trans_lt (by linarith only [hu' x,hu' (x+project L v)])
  have hp : Domain p := ⟨ht,hk,hm⟩
  obtain ⟨δ,hd,hh⟩ := testing hp m he
  refine ⟨δ,hd,?_⟩
  intro s hs n hn
  obtain ⟨r,N,hr,hl⟩ := Frame.local ht hp.agree hs hd
  refine ⟨r,N,hr,?_⟩
  intro q hq ht' hk' L hL u hu hc x v hv
  have he' : Faint.cost q u ≤ s := by
    rwa [Faint.cost_eq,hu,mul_one,Pin.bottom_eq,neg_mul,sub_neg_eq_add]
  exact hh q L s n ⟨hs,hn,hl q hq ⟨ht',hk'⟩ L hL⟩ u hu he' x v hv

end XY.Square.Radius
