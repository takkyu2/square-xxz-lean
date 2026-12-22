module

public import XXZ.AimDesign

/-!
# A uniform lower bound at zero tilt by simultaneous realization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

def addresses (P : Marks X) : Fin (P.n+2) → X :=
  Fin.cons P.left (Fin.cons P.right (fun k : Fin P.n => P.point k))

theorem hit_bound {J : Marks (Site L)} (hq : Zone q.1 q.2.1) (hr : 0 ≤ r)
    (hh : hit p q ε (addresses J)) :
    totalWeight J.n * magnetization p - (4+r)*ε ≤ J.value q r 0 := by
  obtain ⟨u,hu,he,hh⟩ := hh
  have ha : magnetization p - ε ≤ light u J.left := by simpa [addresses,light] using (hh 0).le
  have hb : magnetization p - ε ≤ light u J.right := by
    simpa [addresses,light] using (hh (Fin.succ 0)).le
  have hc (k) (hk : k < J.n) : magnetization p - ε ≤ light u (J.point k) := by
    simpa only [addresses,light,Fin.cons_succ] using (hh (Fin.succ (Fin.succ ⟨k,hk⟩))).le
  have hv : cost q u < ε := by rwa [cost_eq,hu,mul_one]
  refine le_trans ?_ (value_ge hq hr J 0 hu)
  rw [Marks.score,zero_mul,add_zero]
  linarith only [J.lower ha hb hc,mul_le_mul_of_nonneg_left hv.le hr,
    mul_le_mul_of_nonneg_right (total_mem J.n).2 ((cost_nn q u).trans hv.le)]

theorem zero_high (l : Road F p) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2)
    (i j : Cell) (he : 0 < ε) :
    ∀ᶠ a in rounds F, totalWeight a.1 * magnetization p - ε ≤
      funval i j (l.z a.2) (l.L a.2) a.1 0 := by
  rw [rounds,eventually_curry_iff]
  refine Eventually.of_forall fun n => ?_
  have hp : 0 < 4+(n:ℝ) := by positivity
  obtain ⟨s,N,hs,h⟩ := simultaneous ht ha (n+2) (div_pos he hp)
  filter_upwards [l.far.eventually (eventually_ge_atTop N),
    l.close.eventually (Metric.ball_mem_nhds p hs),l.zone] with a hL hq hz
  let J := pins i j (l.L a) n
  have hb := hit_bound (J:=J) hz (Nat.cast_nonneg n)
    (h _ (Metric.mem_ball.mp hq) hz _ hL (addresses J))
  rw [mul_div_cancel₀ _ hp.ne'] at hb
  exact hb

end XY.Square.Aim
