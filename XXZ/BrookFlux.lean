module

public import XXZ.BrookBand

/-!
# Signed time displacement on each individual turn loop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

abbrev Loop (u : Story L N) := Component (Region.turns u)

variable (ho : 2 ∣ L+3) (u : Story L N)

def orbit (r : Loop u) : Finset (Mark L N) := univ.filter fun z => loopAt u z = r

def flux (δ : ℝ) (r : Loop u) (g : Mark L N → ℝ) :=
  ∑ z ∈ orbit u r, δ * (Crown.sign ho z.2:ℝ) * g z

def full (δ : ℝ) (g : Mark L N → ℝ) := ∑ r, |flux ho u δ r g|

theorem sum_orbit (G : Mark L N → Loop u → ℝ) :
    ∑ r, ∑ z ∈ orbit u r, G z r = ∑ z, G z (loopAt u z) := by
  simp only [orbit,sum_filter]
  rw [sum_comm]
  simp

theorem flux_sum (δ : ℝ) (g : Mark L N → ℝ) (b : Loop u → ℝ) :
    ∑ r, flux ho u δ r g * b r =
      ∑ z, δ * (Crown.sign ho z.2:ℝ) * g z * b (loopAt u z) := by
  simp only [flux,Finset.sum_mul]
  exact sum_orbit _ (fun z r => δ * (Crown.sign ho z.2:ℝ) * g z * b r)

theorem full_eq (δ : ℝ) (Q : Fin N → Site L → ℝ) :
    ∃ v : Film L N, Crown.Valid (Region.turns u) v ∧
      full ho u δ (fun z => Q z.1 z.2) = ∑ i, δ * Canal.dot ho (Q i) (v i) := by
  let g := fun z : Mark L N => Q z.1 z.2
  let b := fun r => decide (0 ≤ flux ho u δ r g)
  refine ⟨color _ b,valid_color _ _,?_⟩
  have he (r : Loop u) : |flux ho u δ r g| = flux ho u δ r g * Facet.val (b r) := by
    by_cases h : 0 ≤ flux ho u δ r g
    · simp [b,h,Facet.val,abs_of_nonneg h]
    simp [b,h,Facet.val,abs_of_neg (not_le.mp h)]
  rw [full,show (fun z : Mark L N => Q z.1 z.2) = g from rfl]
  simp_rw [he]
  rw [flux_sum ho u δ g (fun r => Facet.val (b r)),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Canal.dot,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Canal.current,color,g,loopAt,Ice.atMark]
  ring

end XY.Square.Brook
