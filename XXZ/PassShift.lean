module

public import XXZ.PassLift

/-!
# Removing a uniform bond phase on a local patch in configuration space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}

def drive (i : Edge L) (σ : Config (Site L)) :=
  if i.2 then 0 else XY.bit σ i.1 - XY.bit σ (tip i)

def strain (ψ : Wave (Site L)) (f : SwapTail.Test (Site L)) (i : Edge L) :=
  ∑ σ, ‖ψ σ‖ * ‖ψ (stepAt i σ)‖ * (drive i σ + f σ - f (stepAt i σ))^2

theorem strain_nn (ψ : Wave (Site L)) (f : SwapTail.Test (Site L)) (i : Edge L) :
    0 ≤ strain ψ f i := sum_nonneg fun _ _ => by positivity

def moment (v : Site L → ℝ) (σ : Config (Site L)) := ∑ x, v x * XY.bit σ x

theorem exchange (v : Site L → ℝ) (x y : Site L) (σ : Config (Site L)) :
    moment v (SwapTail.turn x y σ) - moment v σ =
      (v y-v x)*(XY.bit σ x - XY.bit σ y) := by
  by_cases h : x = y
  · subst y; simp [SwapTail.turn_apply]
  rw [moment,moment,← sum_sub_distrib,← add_sum_erase _ _ (mem_univ x),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm h,mem_univ y⟩)]
  rw [sum_eq_zero (s:=((univ.erase x).erase y))]
  · simp only [XY.bit,SwapTail.turn_apply,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  intro i hi
  obtain ⟨hy,hi⟩ := mem_erase.mp hi
  simp [XY.bit,SwapTail.turn_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 hy]

theorem insert (v : Site L → ℝ) (hx : σ x = false) : moment v (toggle x σ) = moment v σ + v x := by
  rw [← sub_eq_iff_eq_add',moment,moment,← sum_sub_distrib,← add_sum_erase _ _ (mem_univ x)]
  rw [sum_eq_zero (s:=univ.erase x)]
  · simp [XY.bit,toggle,hx]
  intro i hi
  simp [XY.bit,toggle,(mem_erase.mp hi).1]

theorem debit_eq {v : Site L → ℝ} (hv : v (tip i) - v i.1 = if i.2 then 0 else 1)
    (ψ : Wave (Site L)) (f : SwapTail.Test (Site L)) :
    debit ψ (f - moment v) (stepAt i) = strain ψ f i := by
  apply sum_congr rfl
  intro σ _
  have he : moment v (stepAt i σ) - moment v σ = drive i σ := by
    rw [stepAt,exchange,hv,drive]
    cases i.2 <;> simp
  simp only [Pi.sub_apply,← he]
  ring

end XY.Square.Pass
