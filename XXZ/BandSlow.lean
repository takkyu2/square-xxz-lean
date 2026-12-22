module

public import XXZ.BandScale
public import XXZ.BandParts

/-!
# Choosing slowly growing spatial tests for an arbitrary cooling sequence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem diagonalize {a : ι → ℕ} (ha : Tendsto a F atTop)
    {J : ι → ℕ → Prop} (h : ∀ n, ∀ᶠ i in F, J i n) :
    ∃ N : ι → ℕ, Tendsto N F atTop ∧ (∀ i, N i ≤ a i) ∧ ∀ᶠ i in F, J i (N i) := by
  let N := fun i => Nat.findGreatest (J i) (a i)
  refine ⟨N,tendsto_atTop.2 fun n => ?_,fun _ => Nat.findGreatest_le _,?_⟩
  · filter_upwards [ha.eventually (eventually_ge_atTop n),h n] with i hi hj
    exact Nat.le_findGreatest hi hj
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (Nat.zero_le _) hi

def Suitable (p : Parameters) := |p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)

def coherent (p : Parameters) (L R : ℕ) (a b : ℝ) := ∀ v : Wave (Site L),
  mass v = 1 → Faint.cost p v ≤ a →
  ‖ev v (wide L R false) - ev v (ladder 0 false)‖ ≤ b

theorem mean_bound (v : Wave (Site L))
    (h : ∀ y : Site R, ‖ev v (ladder (windowMap L R y) false) - ev v (ladder 0 false)‖ ≤ b) :
    ‖ev v (wide L R false) - ev v (ladder 0 false)‖ ≤ b := by
  let t := ev v (ladder 0 false)
  let g := fun y => ev v (ladder (windowMap L R y) false)
  have he : ev v (wide L R false) - t =
      (↑(volume R)⁻¹:ℂ) * ∑ y, (g y-t) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,wide,ev_smul,collective,ev_sum]
    change ((↑(volume R)⁻¹:ℂ) * ∑ y, g y) - t = _
    simp only [volume,Complex.ofReal_natCast,Complex.ofReal_inv]
    have hn : (Fintype.card (Site R) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=Site R)).ne'
    field_simp
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (volume_pos _)),
    inv_mul_le_iff₀ (volume_pos _)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun i _ => h i).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul]; rfl))

theorem fixed (l : Road F p) (ht : 0 < p.1) (hp : Suitable p)
    {a : ι → ℝ} (ha : Tendsto a F (𝓝 0)) (R : ℕ) (hb : 0 < b) :
    ∀ᶠ i in F, coherent (l.z i) (l.L i) R (a i) b := by
  have h : ∀ᶠ i in F, ∀ y : Site R, ∀ v : Wave (Site (l.L i)), mass v = 1 →
      Faint.cost (l.z i) v ≤ a i →
      ‖ev v (ladder (windowMap (l.L i) R y) false) - ev v (ladder 0 false)‖ ≤ b := by
    apply eventually_all.mpr
    intro y
    obtain ⟨s,N,hs,hu⟩ := Aim.uniform_phase ht hp (liftSite R y) 0 hb
    filter_upwards [l.zone,l.close.eventually (Metric.ball_mem_nhds p hs),
      l.far.eventually (eventually_ge_atTop N),ha.eventually (gt_mem_nhds hs)] with i hi hj hk hl v hv hc
    have he := hu _ (Metric.mem_ball.mp hj) hi.pos hi.bound _ hk v hv (by
      rw [cost_eq,hv,mul_one,bottom_eq,neg_mul,sub_neg_eq_add] at hc
      exact hc.trans_lt hl) 0
    simpa only [windowMap,Function.comp_apply,zero_add,project_zero] using he.le
  exact h.mono fun _ hi v hv hc => mean_bound v fun y => hi y v hv hc

end XY.Square.Band
