module

public import XXZ.ReachFixed

/-!
# Convex parameter neighborhoods with a common bound on local energy and velocity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reach

open Finset Matrix Selection Pulse.Iso Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {p z : Parameters} {ω η : State} {x y : Cell}

def area (p : Parameters) (r : ℝ) : Set Parameters :=
  Metric.ball p r ∩ {z | Side z}

theorem in_area (hp : Side p) (ha : 0 < a) : p ∈ area p a := ⟨Metric.mem_ball_self ha,hp⟩

theorem convex_side : Convex ℝ {z : Parameters | Side z} := by
  intro p hp q hq a b ha hb he
  change Side p at hp
  change Side q at hq
  change Side (a • p+b • q)
  have hx := abs_le.mp hp.1.bound
  have hy := abs_le.mp hq.1.bound
  have ht : 0 < a*p.1+b*q.1 := by
    rcases ha.eq_or_lt with rfl|h
    · have := hq.1.pos
      rw [zero_add] at he
      rw [he,zero_mul,zero_add,one_mul]
      assumption
    have := hp.1.pos
    have := hq.1.pos
    positivity
  have hl : -(2*(a*p.1+b*q.1)) < a*p.2.1+b*q.2.1 := by
    rcases ha.eq_or_lt with rfl|h
    · rw [zero_add] at he
      show -(2*(0*p.1+b*q.1)) < 0*p.2.1+b*q.2.1
      rw [he,zero_mul,zero_add,one_mul,zero_mul,zero_add,one_mul]
      exact hq.2
    linarith only [mul_lt_mul_of_pos_left hp.2 h,mul_le_mul_of_nonneg_left hy.1 hb]
  have hu : a*p.2.1+b*q.2.1 ≤ 2*(a*p.1+b*q.1) := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
  exact ⟨⟨ht,abs_le.mpr ⟨hl.le,hu⟩⟩,hl⟩

theorem convex_area (p : Parameters) (a : ℝ) : Convex ℝ (area p a) :=
  (convex_ball ..).inter convex_side

def chargeCost (z : Parameters) :=
  1 + Near.speed z.1 z.2.1 z.2.2 + 361 + 16*Near.magnitude z.1 z.2.1 z.2.2 +
    (1 + 16*Near.magnitude z.1 z.2.1 z.2.2 + 32*Expansion.B z.1 z.2.1 z.2.2)/z.1

theorem cost_range (hz : Side z) (he : chargeCost z ≤ D) : Range D z.1 z.2.1 z.2.2 := by
  have ht := hz.1.pos
  have hm : 0 ≤ Near.magnitude z.1 z.2.1 z.2.2 := by unfold Near.magnitude; positivity
  have hb : 0 ≤ Expansion.B z.1 z.2.1 z.2.2 := by unfold Expansion.B; positivity
  let R := (1+16*Near.magnitude z.1 z.2.1 z.2.2+32*Expansion.B z.1 z.2.1 z.2.2)/z.1
  have hr : 0 ≤ R := by unfold R; positivity
  change 1 + Near.speed z.1 z.2.1 z.2.2 + 361 + 16*Near.magnitude z.1 z.2.1 z.2.2 + R ≤ D at he
  unfold Near.speed at he
  have hu := (div_le_iff₀ ht).mp (show R ≤ D by linarith)
  exact ⟨hz.1,by linarith,by unfold Near.speed; linarith,by linarith,
    by linarith,by linarith,by linarith⟩

theorem local_range (hp : Side p) : ∃ D a : ℝ, 1 ≤ D ∧ 0 < a ∧
    ∀ z ∈ area p a, Range D z.1 z.2.1 z.2.2 := by
  have ht := hp.1.pos
  have hh : ContinuousAt chargeCost p := by
    unfold chargeCost Near.speed Near.magnitude Expansion.B
    fun_prop (disch := exact ht.ne')
  let D := chargeCost p + 1
  have hn : {z | chargeCost z < D} ∈ 𝓝 p := hh (gt_mem_nhds (lt_add_one _))
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨D,a,(cost_range hp (lt_add_one _).le).one,ha,
    fun _ hz => cost_range hz.2 (le_of_lt (hb hz.1))⟩

end XY.Square.Reach
