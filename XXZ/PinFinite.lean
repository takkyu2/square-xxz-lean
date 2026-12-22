module

public import XXZ.PinLinear

/-!
# Finite collections of moving sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {ι : Type*} {U : Ultrafilter ι} {Y : ι → Type} [∀ i, Fintype (Y i)]
  {H P Q : (i : ι) → Op (Y i)}
variable {X : Type}

theorem probe_zero (X : Type) [Fintype X] : Probe (0 : Op X) 0 := by
  refine ⟨le_rfl,by simp [IsHermitian],?_,?_,?_⟩
  · intro ψ _
    simp [ev]
  · intro z _
    rw [smul_zero]
    exact (Push.zero (0: Op X →L[ℂ] ℂ)).ready
  intro φ C s _ _
  rw [smul_zero]
  exact Push.zero φ

theorem probe_sum {Y : Type} (F : Finset X) [Fintype Y] (g : X → Y) :
    Probe (∑ j ∈ F, W (g j)) F.card := by
  induction F using Finset.induction_on with
  | empty => simpa using probe_zero Y
  | @insert j F hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_comm (F.card:ℝ)]
    exact (probe_W _).add ih

theorem Whole.none (hh : Whole U H) : speed U H 0 = 0 := by
  have he : Tests (Y:=Y) U 0 0 := Eventually.of_forall fun i => probe_zero _
  have ht := (hh.order he).bounds
  exact le_antisymm ht.2 ht.1

theorem Whole.sum (hh : Whole U H) (F : Finset X) (g : (i : ι) → X → Y i) :
    speed U H (fun i => ∑ j ∈ F, W (g i j)) =
      ∑ j ∈ F, speed U H (fun i => W (g i j)) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact hh.none
  | @insert j F hj ih =>
    simp only [sum_insert hj]
    have he := hh.linear
      (P:=fun i => W (g i j)) (a:=1) (Eventually.of_forall fun _ => probe_W _)
      (Q:=fun i => ∑ k ∈ F, W (g i k)) (b:=F.card) (Eventually.of_forall fun i =>
        probe_sum F (g i))
    rw [← ih]
    exact he

end XY.Square.Pin
