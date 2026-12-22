module

public import XXZ.CanalTrace

/-!
# A marked history contributes a positive term in the enlarged transfer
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

variable (d : Gate L)

def fits (l : Letter L) (σ ρ τ : Config (Site L)) :=
  Match d.slots ρ τ ∧ match l with
  | none => σ = ρ
  | some m => if m ∈ d.cut then Quiet m.1 σ ρ else Paired (some m) σ ρ

def amount (l : Letter L) (σ ρ : Config (Site L)) :=
  match l with
  | none => (0:ℝ)
  | some m => if m ∈ d.cut then 0 else d.f m.1 σ - d.f m.1 ρ

def bits (l : Letter L) :=
  match l with
  | none => 0
  | some m => if m ∈ d.cut then 2 else 0

theorem image_match (ho : 2 ∣ L+3) (σ ρ : Config (Site L)) :
    Match d.slots (dye ho σ) (dye ho ρ) ↔ Match d.slots σ ρ := by
  simp only [Match,dye_eq]

theorem local_lower (ho : 2 ∣ L+3) (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    {l : Letter L} {σ ρ τ : Config (Site L)} (ha : fits d l σ ρ τ) :
    Crown.mass t K δ l * Real.exp (amount d l (dye ho σ) (dye ho ρ)) *
      (2:ℝ)^bits d l ≤ normal d.toFrame t K δ l (dye ho σ) (dye ho ρ) := by
  obtain ⟨_,ha⟩ := ha
  cases l with
  | none =>
    change σ = ρ at ha
    simp [normal,amount,bits,Crown.mass,ha]
  | some m =>
    have hm := mul_pos hd (rate_pos ht hk m)
    by_cases hh : m ∈ d.cut
    · have hq : Quiet m.1 σ ρ := by simpa [hh] using ha
      have hf := (quiet_dye ho m.1 σ ρ).mpr hq
      simp only [normal,amount,bits,Crown.mass,hh,hf,ite_true,Real.exp_zero,mul_one,true_and]
      apply mul_le_mul_of_nonneg_left _ hm.le
      norm_num; split <;> positivity
    have he : Paired (some m) σ ρ := by simpa [hh] using ha
    have hx : Allowed (some m) (dye ho σ) (dye ho ρ) := by
      rwa [← paired_iff ho,dye_dye,dye_dye]
    simp [normal,amount,bits,hh,hx]

end XY.Square.Canal
