module

public import XXZ.QuayStep

/-!
# Summable moment losses for successive doubling of the refinement count
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

theorem pair {f g : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hy : 1 ≤ y)
    (hf : Sleet.Cost w Z c (fun x => Dawn.slope a y*f x))
    (hg : Sleet.Cost w Z c (fun x => a*(2*y)*g x)) :
    Sleet.Cost w Z c (fun x => Dawn.slope a (2*y)*(f x+g x)) := by
  have he : 0 < 4*y-1 := by linarith
  have hu : 0 < 2*y-1 := by linarith
  have h := Dawn.mix hw (show 0 ≤ (2*(2*y-1))/(4*y-1) by positivity)
    (show 0 ≤ 1/(4*y-1) by positivity) (by rw [← add_div,div_eq_iff he.ne']; ring) hf hg
  refine h.le hw fun x => le_of_eq ?_
  rw [Dawn.slope,Dawn.slope,show 2*(2*y)-1=4*y-1 by ring]
  field_simp

theorem combine (h : Split p q) (Q E : q.Blocks → Story L N → Prop)
    (ha : 0 ≤ a) (hy : 1 ≤ y) (hc : 0 ≤ c) (b : ℝ) (hb : 0 ≤ b)
    (hf : Priced M.weight M.norm c (Dawn.slope a y*(8*b)) Q)
    (hg : Priced M.weight M.norm c (a*(2*y)*(8*b)) E) :
    Priced M.weight M.norm c (Dawn.slope a (2*y)*b) (inheritBad h Q E) := by
  intro S
  let T := S.image h.up
  have hh : c*T.card ≤ c*S.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) hc
  have hv := (hf T).raise M.hz hh
  have hu := (hg T).raise M.hz hh
  simp only [mul_assoc (Dawn.slope a y),mul_assoc (a*(2*y))] at hv hu
  have hh' := pair M.hw hy hv hu
  refine hh'.le M.hw fun u => ?_
  have hn : 0 ≤ Dawn.slope a (2*y) := by
    unfold Dawn.slope; have : 0 < 2*(2*y)-1 := by linarith
    have : 0 < y := by linarith
    positivity
  dsimp only [T]
  linarith only [mul_le_mul_of_nonneg_left (step h Q E S u)
    (mul_nonneg hn hb)]

end XY.Square.Quay
