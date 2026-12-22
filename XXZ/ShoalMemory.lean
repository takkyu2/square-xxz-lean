module

public import XXZ.ShoalSide

/-!
# Remembering the last boundary hit along a loop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

omit [Fintype X] in
def high (f : Equiv.Perm X) (T : X → Option Bool) (x : X) :=
  ∃ k : ℕ, T ((f.symm^k) x) = some true ∧ ∀ j < k, T ((f.symm^j) x) = none

omit [Fintype X] in
theorem memory (f : Equiv.Perm X) (T : X → Option Bool) (x : X) (b : Bool)
    (h : T x = some b) : high f T x ↔ b = true := by
  refine ⟨?_,fun he => ⟨0,by simpa [he] using h,by simp⟩⟩
  rintro ⟨_|n,ha,hb⟩
  · simpa [h] using ha
  have := hb 0 (Nat.succ_pos n)
  simp [h] at this

omit [Fintype X] in
theorem persist (f : Equiv.Perm X) (T : X → Option Bool) (x : X)
    (h : T (f x) = none) : high f T (f x) ↔ high f T x := by
  constructor
  · rintro ⟨_|n,ha,hb⟩
    · simp [h] at ha
    refine ⟨n,by simpa [pow_succ] using ha,fun j hj => ?_⟩
    simpa [pow_succ] using hb (j+1) (by omega)
  rintro ⟨n,ha,hb⟩
  refine ⟨n+1,by simpa [pow_succ] using ha,?_⟩
  rintro (_|j) hj
  · simpa using h
  simpa [pow_succ] using hb j (by omega)

end XY.Square.Shoal
