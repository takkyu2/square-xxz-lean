module

public import XXZ.BandsFringe

/-!
# Factorial local moment estimates from both ends of an energy moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso
open scoped Matrix.Norms.L2Operator
open Strand

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}
  {n m : ℕ} {A B : Op (Site L)} {s : Finset (Site L)}

theorem step_budget (hk : 0 ≤ K) (hu : K ≤ 2) (h : Pack (Site L) n a A) :
    Pack (Site L) (n+1) (8*n*a) (adOp (hamiltonian (1/2) K (2*K) L) A) := by
  induction h with
  | atom s hs h ha => exact step_local hk hu hs h ha
  | add _ _ h g => rw [ad_linear,mul_add]; exact h.add g
  | scale z _ h => rw [ad_smul,mul_left_comm _ ‖z‖]; exact .scale z h
  | bound _ _ h => exact h.bound (by gcongr)

def cost (n : ℕ) : ℝ := 8^n*n.factorial/2

theorem pack_chain (hk : 0 ≤ K) (hu : K ≤ 2) (q : Bool) (i : Site L) (n : ℕ) :
    Pack (Site L) (n+1) (cost n) (chain (1/2) K q i n) := by
  induction n with
  | zero =>
    rw [chain,show cost 0 = 1/2 by norm_num [cost]]
    refine .atom {i} (by simp) ?_ (axis_norm ..)
    intro j hj d
    exact comm_spin q (fun b => ladder_commute (by simpa using hj) d b)
  | succ n ih =>
    rw [chain,show cost (n+1) = 8*((n+1:ℕ):ℝ)*cost n by
      simp only [cost,pow_succ,Nat.factorial_succ,Nat.cast_mul]; ring]
    exact step_budget hk hu ih

theorem ev_bound_norm (hm : mass ψ = 1) (A : Op (Site L)) :
    |(ev ψ A).re| ≤ ‖A‖ := by
  have hp := Pulse.val_norm ψ A
  have hn := Pulse.val_norm ψ (-A)
  rw [Pulse.val,ev_neg,Complex.neg_re,norm_neg,hm,mul_one] at hn
  rw [Pulse.val,hm,mul_one] at hp
  exact abs_le.mpr ⟨neg_le.mp hn,hp⟩

theorem mode_bound (hk : 0 ≤ K) (hu : K ≤ 2) (hg : Ground (1/2) K (2*K) L ψ)
    (q : Bool) (x : Cell) (n m : ℕ) : |modeCost hg q x (n+m)| ≤ cost n * cost m := by
  rw [modeCost,coeff,product]
  exact (ev_bound_norm hg.1 _).trans (((pack_chain hk hu q _ n).adj.mul
    (pack_chain hk hu q _ m)).le)

theorem mixed_bound (hk : 0 ≤ K) (hu : K ≤ 2) (hg : Ground (1/2) K (2*K) L ψ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (x : Cell) (n m : ℕ) :
    |mixedCost hg a x (n+m)| ≤ cost n * cost m := by
  rw [mixedCost]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  linarith only [mul_le_mul_of_nonneg_left (mode_bound hk hu hg false x n m) (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left (mode_bound hk hu hg true x n m) ha.1]

end XY.Square.Bands
