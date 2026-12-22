module

public import XXZ.PinBox

/-!
# Translating a single pin and summing the quarter-turned local moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}

theorem translate_W (ψ : Wave (Site L)) (x i : Site L) :
    ev (translate L x ψ) (W (x+i)) = ev ψ (W i) := by
  have h (d : Bool) : ev (translate L x ψ) (ladder (x+i) d) = ev ψ (ladder i d) := by
    simpa only [translate,pureMoments,relabel_cons,relabel_nil,Equiv.coe_addLeft,wordOp_cons,wordOp_nil,mul_one]
      using move_moment (Equiv.addLeft x) ψ [(i,d)]
  rw [W,W,ev_smul,ev_sub,h,h,ev_smul,ev_sub]

theorem rate_le_site (hp : Zone p.1 p.2.1) (hs : 0 < s) (i j : Site L) :
    rate (gen p L) (W i) s ≤ rate (gen p L) (W j) s := by
  have ht := gen_base hp L
  obtain ⟨v,hv,he⟩ := rate_at ht (probe_W i) hs
  have hu : mass (translate L (j-i) v) = 1 := (move_mass _ _).trans hv
  have hw := translate_W v (j-i) i
  rw [sub_add_cancel] at hw
  rw [he]
  exact le_trans (le_of_eq (by rw [gen_ev p hv,gen_ev p hu,hw,translate_energy]))
    (rate_ge ht (probe_W j) hs hu)

theorem rate_site (hp : Zone p.1 p.2.1) (hs : 0 < s) (i j : Site L) :
    rate (gen p L) (W i) s = rate (gen p L) (W j) s :=
  le_antisymm (rate_le_site hp hs i j) (rate_le_site hp hs j i)

theorem sum_W (j : X → Site L) [Fintype X] (ψ : Wave (Site L)) :
    (ev ψ (∑ i, W (j i))).re =
      2 * ∑ i, (pureMoments (Ray.quarter ψ) [(j i,false)]).re := by
  rw [ev_sum,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← quarter_ev,pauliX,ev_add,← show (ladder (j i) false)ᴴ = ladder (j i) true from ladder_adj ..,
    ev_adjoint,Complex.add_re,Complex.conj_re,two_mul]
  simp [pureMoments]

end XY.Square.Pin
