module

public import XXZ.CanalMatch

/-!
# Cut edges and an independently tilted hop on each bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def ends (e : Edge L) : Finset (Site L) := {e.1,tip e}

theorem ends_norm (e : Edge L) : ‖free (ends e)‖ ≤ 4 := by
  have hn : (ends e).card ≤ 2 := by
    unfold ends
    exact (card_insert_le ..).trans (by simp)
  refine (free_norm _).trans ?_
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans (by norm_num)

theorem ends_match (e : Edge L) (σ τ : Config (Site L)) :
    Match (ends e) σ τ ↔ Quiet e σ τ := by
  simp [Match,ends,Quiet,incident]

theorem ends_value (e : Edge L) {v : Wave (Site L)} (hv : XY.mass v = 1) :
    (ev v (free (ends e))).re ≤ 4 := by
  refine (Complex.re_le_norm _).trans ((Response.val_bound ..).trans ?_)
  rw [hv,mul_one]
  exact ends_norm _

structure Frame (L : ℕ) where
  V : Frost.Field (Site L)
  f : Edge L → Frost.Field (Site L)
  cut : Finset (Record L)

variable (d : Frame L)

def skew (m : Record L) : Op (Site L) :=
  conjugate (d.f m.1) (stamp m)

def extra (m : Record L) : Op (Site L) :=
  if m ∈ d.cut then (4:ℂ) • free (ends m.1) else 0

def primary (t K : ℝ) : Op (Site L) :=
  ∑ m : Record L, (Crown.rate t K m:ℂ) • skew d m

def excess (t K : ℝ) : Op (Site L) :=
  ∑ m : Record L, (Crown.rate t K m:ℂ) • extra d m

def toll (t K : ℝ) := 16 * ∑ m ∈ d.cut, Crown.rate t K m

end XY.Square.Canal
