module

public import XXZ.SwapRoute

/-!
# Local transport under a uniform one-edge tail bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}

def action (ψ : Wave (Site L)) (F : Finset (Edge L)) (f : Test (Site L)) :=
  ∑ i ∈ F, debit ψ f (stepAt i)

theorem action_pos (ψ : Wave (Site L)) (F : Finset (Edge L)) (f : Test (Site L)) :
    0 ≤ action ψ F f := sum_nonneg fun _ _ => debit_pos ..

structure Control (ψ : Wave (Site L)) (a p : ℝ) : Prop where
  ample : 1 ≤ a
  nonneg : 0 ≤ p
  step : ∀ i, Sure ψ p (fun σ => ‖ψ σ‖ ≤ a * ‖ψ (stepAt i σ)‖)

theorem Control.pos (h : Control ψ a p) : 0 < a := zero_lt_one.trans_le h.ample

theorem Control.succ (ha : 1 ≤ a) (hr : 0 ≤ r) (n : ℕ) :
    2*(a*r + a^2*((4*a^2)^n*r)) ≤ (4*a^2)^(n+1)*r := by
  have hh : a ≤ a^2 := by nlinarith
  have he := one_le_pow₀ (show 1 ≤ 4*a^2 by linarith) (n:=n)
  have hj := hh.trans (le_mul_of_one_le_right (sq_nonneg a) he)
  rw [pow_succ _ n]
  linarith only [mul_le_mul_of_nonneg_right hj hr]

theorem Run.safe (h : Run F n e) (hc : Control ψ a p) :
    Safe ψ (a^n) ((4*a^2)^n*p) (fun f => (4*a^2)^n * action ψ F f) e := by
  have ha := hc.pos
  have hp := hc.nonneg
  induction h with
  | stay n =>
    exact (Safe.refl ψ).extend (one_le_pow₀ hc.ample) (by positivity)
      (fun f => mul_nonneg (by positivity) (action_pos ..))
  | @put n i d hi _ ih =>
    have he := Safe.edge ha.le (hc.step i)
    refine (he.trans ih ha.le).extend (by rw [pow_succ']) ?_ (fun f => ?_)
    · apply le_trans _ (Control.succ hc.ample hp n)
      linarith only [le_mul_of_one_le_left hp hc.ample,hp,
        mul_nonneg (sq_nonneg a) (show 0 ≤ (4*a^2)^n*p by positivity)]
    apply le_trans _ (Control.succ hc.ample (action_pos ..) n)
    have hu : debit ψ f (stepAt i) ≤ action ψ F f :=
      single_le_sum (fun _ _ => debit_pos ..) hi
    linarith only [mul_le_mul_of_nonneg_left hu ha.le]

def charge (D t : ℝ) (n : ℕ) := 4*(2*n+1:ℝ)*D*((n:ℝ)+1)/4^n/t

theorem control (ht : 0 < t) (hh : 0 < h) (hh' : h ≤ 1) (hg : FieldGround t K μ h E L ψ)
    (hn : 0 < n) (ha : 1 ≤ a) (hb : loss (32*B t K μ) n ≤ a*t) :
    Control ψ a (charge (32*B t K μ) t n) := by
  have hD := B_pos t K μ
  refine ⟨ha,by unfold charge; positivity,?_⟩
  rintro ⟨x,k⟩ S hS
  unfold charge wt
  rw [le_div_iff₀' ht]
  apply rare ht hh hh' hg hn x k S
  intro σ hσ
  have hv := not_le.mp (hS σ hσ)
  change a * ‖ψ (σ ∘ Equiv.swap x (x+project L (step k)))‖ < ‖ψ σ‖ at hv
  constructor
  · intro hx
    rw [show σ ∘ Equiv.swap x (x + project L (step k)) = σ from
      funext (Equiv.apply_swap_eq_self hx)] at hv
    exact (le_mul_of_one_le_left (norm_nonneg _) ha).not_gt hv
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  rw [mul_comm a t,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv.le ht.le

theorem Walk.safe (h : Walk F n x y) (hc : Control ψ a p) (hn : 2*n ≤ m) :
    Safe ψ (a^m) ((4*a^2)^m*p) (fun f => (4*a^2)^m * action ψ F f) (turn x y) :=
  (h.run.increase hn).safe hc

theorem Safe.sure {w : Test (Site L) → ℝ} (h : Safe ψ a p w e) :
    Sure ψ p (fun σ => ‖ψ σ‖ ≤ a * ‖ψ (e σ)‖) := by
  obtain ⟨_,hp,ha,_⟩ := h.exists_set
  exact hp.mono le_rfl ha

end XY.Square.SwapTail
