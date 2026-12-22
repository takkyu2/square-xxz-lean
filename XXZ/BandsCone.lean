module

public import XXZ.BandsFourier
public import XXZ.SwapBall

/-!
# Manhattan support of arbitrary iterated commutators on a torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open SwapTail

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {n m : ℕ} {x y z i j : Site L} {A B : Op (Site L)}

def Light (n : ℕ) (x : Site L) (A : Op (Site L)) : Prop :=
  ∀ y, ¬Close n x y → ∀ a, Commute A (ladder y a)

theorem comm_spin (q : Bool) (h : ∀ a, Commute A (ladder y a)) : Commute A (axis q y) := by
  cases q
  · exact ((h true).add_right (h false)).smul_right _
  exact (((h true).mul_right (h false)).sub_right
    ((Commute.one_right _).smul_right _)).smul_right _

theorem comm_piece (hi : ∀ a, Commute A (ladder i a)) (hj : ∀ a, Commute A (ladder j a))
    (t K : ℝ) : Commute A (piece t K (2*K) i j) := by
  have hu := (hi true).mul_right (hi false)
  have hv := (hj true).mul_right (hj false)
  exact (((((hi true).mul_right (hj false)).add_right
    ((hj true).mul_right (hi false))).smul_right _).add_right
      ((hu.mul_right hv).smul_right _)).sub_right ((hu.add_right hv).smul_right _)

theorem light_initial (q : Bool) (x : Site L) : Light 0 x (axis q x) := by
  intro y h a
  have he : y ≠ x := fun e => h (e.symm ▸ Close.refl 0 x)
  exact (comm_spin q (fun b => ladder_commute he a b)).symm

theorem next (x : Site L) (b : Bool) : Close 1 x (x+project L (step b)) :=
  ⟨step b,by cases b <;> simp [SwapTail.count,step],rfl⟩

theorem Light.edge (ha : Light n x A) (he : Close 1 i j) (t K : ℝ)
    (hh : ¬(Close (n+1) x i ∧ Close (n+1) x j)) :
    adOp (piece t K (2*K) i j) A = 0 := by
  have hi : ¬Close n x i := fun h => hh ⟨h.inc (by omega),h.add he⟩
  have hj : ¬Close n x j := fun h => hh ⟨h.add he.symm,h.inc (by omega)⟩
  exact sub_eq_zero.mpr (comm_piece (ha _ hi) (ha _ hj) t K).symm.eq

theorem Light.up (ha : Light n x A) (t K : ℝ) :
    Light (n+1) x (adOp (hamiltonian t K (2*K) L) A) := by
  intro y h a
  rw [box_eq,sum_ad]
  apply Commute.sum_left
  rintro ⟨i,b⟩ _
  let j := i+project L (step b)
  change Commute (adOp (piece t K (2*K) i j) A) _
  by_cases hh : Close (n+1) x i ∧ Close (n+1) x j
  · have hi : y ≠ i := fun e => h (e.symm ▸ hh.1)
    have hj : y ≠ j := fun e => h (e.symm ▸ hh.2)
    have he := (comm_piece (A:=ladder y a) (fun b => ladder_commute hi a b)
      (fun b => ladder_commute hj a b) t K).symm
    have hb := ha y (fun he => h (he.inc (by omega))) a
    exact (he.mul_left hb).sub_left (hb.mul_left he)
  rw [ha.edge (next i b) _ _ hh]
  exact Commute.zero_left _

def chain (t K : ℝ) (q : Bool) (x : Site L) : ℕ → Op (Site L)
  | 0 => axis q x
  | n+1 => adOp (hamiltonian t K (2*K) L) (chain t K q x n)

theorem light (t K : ℝ) (q : Bool) (x : Site L) (n : ℕ) :
    Light n x (chain t K q x n) := by
  induction n with
  | zero => exact light_initial q x
  | succ n ih => exact ih.up t K

end XY.Square.Bands
