module

public import XXZ.FerryLocal

/-!
# Orientation by the signed flux on each selected loop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {T : Finset (Brook.Loop u)} {b : Brook.Loop u → Bool}
  {A : p.Blocks → Prop} {f : p.Blocks → Bool}

def align (ho : 2 ∣ L+3) (δ : ℝ) (u : Story L N) (T : Finset (Brook.Loop u))
    (U : Brook.Loop u → Mark L N → ℝ) (l : Brook.Loop u) :=
  if l ∈ T then if 0 ≤ Brook.flux ho u δ l (U l) then (1:ℝ) else -1 else 0

def aligned (ho : 2 ∣ L+3) (δ : ℝ) (u : Story L N) (T : Finset (Brook.Loop u))
    (U : Brook.Loop u → Mark L N → ℝ) (z : Mark L N) :=
  U (loopAt u z) z * align ho δ u T U (loopAt u z)

theorem align_sum (ho : 2 ∣ L+3) (δ : ℝ) (u : Story L N) (T : Finset (Brook.Loop u))
    (U : Brook.Loop u → Mark L N → ℝ) :
    ∑ l ∈ T, |Brook.flux ho u δ l (U l)| =
      ∑ z, dur ho z δ * aligned ho δ u T U z := by
  conv_lhs => rw [show T = univ.filter (fun l => l ∈ T) by ext; simp]
  simp only [sum_filter]
  have hh (l) : (if l ∈ T then |Brook.flux ho u δ l (U l)| else 0) =
      Brook.flux ho u δ l (U l) * align ho δ u T U l := by
    by_cases h : l ∈ T
    · by_cases hs : 0 ≤ Brook.flux ho u δ l (U l)
      · simp [align,h,hs,abs_of_nonneg hs]
      simp [align,h,hs,abs_of_neg (not_le.mp hs)]
    simp [align,h]
  simp_rw [hh]
  simp only [Brook.flux,Finset.sum_mul]
  simp only [aligned,← mul_assoc,dur]
  exact Brook.sum_orbit u (fun z l =>
    δ * (Crown.sign ho z.2:ℝ) * U l z * align ho δ u T U l)

end XY.Square.Ferry
