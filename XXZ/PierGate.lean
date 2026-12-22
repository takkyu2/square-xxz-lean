module

public import XXZ.PierGrowth

/-!
# Real bond parameters on a finite set of edges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (b h : Edge L → ℝ)

def forceAt (e : Edge L) : ℝ := Crown.sign ho e.1 * b e

def probe (S : Finset (Record L)) (T : Finset (Site L)) : Gate L where
  V := force ho (forceAt ho b)
  f e σ := h e * (Crown.sign ho e.1 * reading ho e.1 σ)
  cut := S
  slots := T

theorem probe_f (S : Finset (Record L)) (T : Finset (Site L))
    (e : Edge L) (σ : Config (Site L)) :
    (probe ho b h S T).f e (dye ho σ) = h e * Canal.current ho σ e.1 := by
  simp [probe,reading,Canal.current]

theorem sign_norm (x : Site L) : |(Crown.sign ho x:ℝ)| = 1 := by
  unfold Crown.sign
  split <;> norm_num

theorem force_abs (e : Edge L) : |forceAt ho b e| = |b e| := by
  rw [forceAt,abs_mul,sign_norm,one_mul]

theorem probe_abs (S : Finset (Record L)) (T : Finset (Site L))
    (e : Edge L) (σ : Config (Site L)) :
    |(probe ho b h S T).f e σ| = |h e| := by
  simp only [probe,abs_mul,sign_norm,read_abs,mul_one]

theorem varies (S : Finset (Record L)) (T : Finset (Site L))
    (e : Edge L) (σ τ : Config (Site L)) :
    |(probe ho b h S T).f e σ - (probe ho b h S T).f e τ| ≤ 2*|h e| := by
  refine (abs_sub ..).trans ?_
  rw [probe_abs,probe_abs,two_mul]

end XY.Square.Pier
