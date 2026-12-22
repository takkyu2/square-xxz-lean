module

public import XXZ.DecayW

/-!
# Odd axial separations in the bulk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


def row (b : Bool) (r y : ℤ) : Cell := if b then (y,r) else (r,y)
def axis (ω : State) (b : Bool) (n : ℕ) := k ω (row b (-(2*(n:ℤ)+1)) 0)

theorem reflected (b : Bool) (m : ℕ) (y : ℤ) (h : 2*m < L+3) :
    Mirror.near b (0 : Site L) (project L (row b m y)) ∧
    Mirror.flip b (0 : Site L) (project L (row b m y)) = project L (row b (-1-m) y) := by
  have hv : (m : Coord L).val = m := ZMod.val_natCast_of_lt (by omega)
  constructor
  · cases b <;> simp [Mirror.near,Mirror.shiftAxis,Mirror.side,row,project,hv,h]
  · cases b <;> simp [Mirror.flip,Mirror.ref,row,project]

theorem row_sub (b : Bool) (m n : ℕ) (x y : ℤ) :
    row b (-1-n) y - row b m x = row b (-(m+n+1:ℤ)) (y-x) := by
  cases b <;> ext <;> simp [row] <;> omega

theorem finite_row {q : Box t K (2*K)} (hq : PureField q) (hr : Zone t K)
    (hk : 0 ≤ K) (he : Even (q.L+3)) (b : Bool) (y : ℤ)
    (hm : 2*m < q.L+3) (hn : 2*n < q.L+3) :
    2*k q.state (row b (-(m+n+1:ℤ)) y) ≤ axis q.state b m + axis q.state b n := by
  obtain ⟨_,_,hg⟩ := hq
  obtain ⟨h1,h2⟩ := reflected b m 0 hm
  obtain ⟨h3,h4⟩ := reflected b n y hn
  have hc := Mirror.y_reflection he hr.pos.le hk hr.bound q.field hg b _ _ _ h1 h3
  rw [h2,h4,uniform_eval q.uniform,uniform_eval q.uniform,uniform_eval q.uniform,
    row_sub,row_sub,row_sub,sub_zero,sub_self,sub_self,← two_mul,← two_mul] at hc
  unfold axis k
  change 2 * (spatialW q.state _).re ≤ (spatialW q.state _).re + (spatialW q.state _).re at hc
  linarith

theorem midpoint {a : Series t K (2*K) ω} (ha : ∀ i, PureField (a.p i)) (hr : Zone t K)
    (hk : 0 ≤ K) (he : ∀ i, Even ((a.p i).L+3)) (b : Bool) (m n : ℕ) (y : ℤ) :
    2*k ω (row b (-(m+n+1:ℤ)) y) ≤ axis ω b m + axis ω b n := by
  have hl (b : Bool) (n : ℕ) :
      Tendsto (fun i => axis (a.p i).state b n) atTop (𝓝 (axis ω b n)) := k_tend a _
  apply le_of_tendsto_of_tendsto ((k_tend a _).const_mul 2) ((hl b m).add (hl b n))
  filter_upwards [a.grows.eventually (eventually_ge_atTop (2*(m+n)))] with i hi
  exact finite_row (ha i) hr hk (he i) _ _ (by omega) (by omega)

end XY.Square.Decay
