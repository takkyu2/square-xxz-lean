module

public import XXZ.SwapTransport

/-!
# A neighbour walk implements the transposition of its endpoints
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

def turn (x y : Site L) := actConfig (Equiv.swap x y)
def stepAt (e : Edge L) := turn e.1 (tip e)

inductive Run (F : Finset (Edge L)) : ℕ → Perm (Site L) → Prop
  | stay (n : ℕ) : Run F n (Equiv.refl _)
  | put {n : ℕ} {i : Edge L} {d : Perm (Site L)} : i ∈ F → Run F n d → Run F (n+1) ((stepAt i).trans d)

inductive Walk (F : Finset (Edge L)) : ℕ → Site L → Site L → Prop
  | stay (x : Site L) : Walk F 0 x x
  | put {n : ℕ} {i : Edge L} {x y z : Site L} : i ∈ F → ((i.1 = x ∧ tip i = y) ∨ (i.1 = y ∧ tip i = x)) →
      Walk F n y z → Walk F (n+1) x z

theorem Run.increase (h : Run F n e) (hle : n ≤ m) : Run F m e := by
  induction h generalizing m with
  | stay => exact .stay _
  | @put n i d hi _ ih =>
    obtain _|k := m
    · omega
    exact .put hi (ih (by omega))

theorem Run.cat (h : Run F n e) (g : Run F m d) : Run F (n+m) (e.trans d) := by
  induction h with
  | stay => exact g.increase (by omega)
  | @put n i r hi _ ih =>
    rw [show n+1+m = n+m+1 by omega]
    exact .put hi ih

theorem Run.edge {i : Edge L} (hi : i ∈ F) : Run F 1 (stepAt i) :=
  .put hi (.stay 0)

theorem Walk.cat (h : Walk F n x y) (g : Walk F m y z) : Walk F (n+m) x z := by
  induction h with
  | stay => simpa
  | @put n i x y z hi he _ ih =>
    rw [show n+1+m = n+m+1 by omega]
    exact .put hi he (ih g)

theorem turn_apply (x y : Site L) (σ) : turn x y σ = σ ∘ Equiv.swap x y := rfl

theorem turn3 (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ((turn x y).trans (turn y z)).trans (turn x y) = turn x z := by
  ext σ w
  simp only [Equiv.trans_apply,turn_apply,Function.comp_apply]
  by_cases hx : w = x
  · subst w
    simp [Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  by_cases hy : w = y
  · subst w
    simp [Equiv.swap_apply_of_ne_of_ne hxy hxz,Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
  by_cases hz : w = z
  · subst w
    simp [Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne hy hz,
    Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne hx hz]

theorem Run.single (x : Site L) (n : ℕ) : Run F n (turn x x) := by
  have he : turn x x = Equiv.refl _ := by ext; simp [turn_apply]
  rw [he]
  exact .stay _

theorem Walk.run (h : Walk F n x y) : Run F (2*n) (turn x y) := by
  induction h with
  | stay => exact Run.single _ _
  | @put n i x y z hi he _ ih =>
    have hu : Run F 1 (turn x y) := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Run.edge hi
      rw [turn,Equiv.swap_comm]
      exact Run.edge hi
    by_cases hx : x = z
    · subst z
      exact Run.single _ _
    by_cases hy : y = z
    · subst z
      exact hu.increase (by omega)
    by_cases hz : x = y
    · subst y
      exact ih.increase (by omega)
    rw [← turn3 hz hy hx]
    exact ((hu.cat ih).cat hu).increase (by omega)

end XY.Square.SwapTail
