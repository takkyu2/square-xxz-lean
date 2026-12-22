module

public import XXZ.KiteSamples

/-!
# Exponential estimates proportional to the number of tested blocks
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

def count (P : I → X → Prop) (S : Finset I) (u : X) := (S.filter fun i => P i u).card

def Priced (w : X → ℝ) (Z c a : ℝ) (P : I → X → Prop) :=
  ∀ S : Finset I, Sleet.Cost w Z (c*S.card) (fun u => a*count P S u)

omit [Fintype I] in
theorem from_rare {P : I → X → Prop} (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z)
    (h : Rare w Z s P) (he : Real.exp (a-s) ≤ c) : Priced w Z c a P := by
  intro S
  exact (Dock.moment hw hz h S a).raise hz (mul_le_mul_of_nonneg_right he (by positivity))

omit [Fintype I] in
theorem Priced.lower {P : I → X → Prop} (h : Priced w Z c a P)
    (hw : ∀ x, 0 ≤ w x) (ha : y ≤ a) : Priced w Z c y P := by
  intro S
  exact (h S).le hw fun u => mul_le_mul_of_nonneg_right ha (by positivity)

theorem Priced.nearby (h : Priced M.weight M.norm c a P) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    Priced M.weight M.norm (27*c) (a/27)
      (fun i u => i ∈ Dike.around p (univ.filter fun j => P j u)) := by
  intro S
  have hS : ((Dike.around p S).card:ℝ) ≤ 27*S.card := by exact_mod_cast Dike.around_size ..
  refine ((h (Dike.around p S)).raise M.hz
    (by linarith [mul_le_mul_of_nonneg_left hS hc])).le M.hw (fun u => ?_)
  let T := (Dike.around p S).filter (fun j => P j u)
  let Q := fun i u => i ∈ Dike.around p (univ.filter fun j => P j u)
  have hc : count Q S u ≤ (Dike.around p T).card := by
    unfold count
    apply card_le_card
    intro i hi
    obtain ⟨hi,hx⟩ := (@mem_filter _ (fun j => Q j u)
      (fun _ => Classical.propDecidable _) _ _).mp hi
    obtain ⟨j,hj,hij⟩ := (Dike.around_mem ..).mp hx
    exact (Dike.around_mem ..).mpr ⟨j,mem_filter.mpr
      ⟨(Dike.around_mem ..).mpr ⟨i,hi,hij.swap⟩,(mem_filter.mp hj).2⟩,hij⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (hc.trans (Dike.around_size ..))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  change a/27 * (count Q S u:ℝ) ≤ a*T.card
  change (count Q S u:ℝ) ≤ 27*(T.card:ℝ) at hh
  linarith! only [mul_le_mul_of_nonneg_left hh ha]

end XY.Square.Quay
