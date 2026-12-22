module

public import XXZ.ShoreVolume

/-!
# Zero internal area forces a single label throughout a coarse cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

theorem constant (s : Tower k p q) (P : p.Blocks → α) (x : q.Blocks)
    (h : ∀ i, s.up i = x → ∀ d, P i = P (i+arrow p d)) :
    ∀ i j, s.up i = x → s.up j = x → P i = P j := by
  let A := fun y => y = x
  have hz : Reef.area p (A ∘ s.up) P = 0 := by
    refine sum_eq_zero fun d _ => sum_eq_zero fun i _ => ?_
    have hh : ¬Reef.Cross (A ∘ s.up) P i (i+arrow p d) := fun he => he.2.2 (h _ he.1 d)
    simp only [Reef.gradient,Reef.edge,Reef.diff,ite_eq_right hh]
  obtain ⟨g,hg⟩ := Reef.round s A P
  have hn := hg.volume_le
  rw [hz,mul_zero,Brook.tally,nonpos_iff_eq_zero,card_eq_zero] at hn
  have he (i : p.Blocks) (hi : s.up i = x) : P i = g x := by
    by_contra hb
    have hv : ∀ z, ¬((A ∘ s.up) z ∧ P z ≠ (g ∘ s.up) z) := by
      simpa only [filter_eq_empty_iff,mem_univ,true_implies] using hn
    exact hv i ⟨hi,by rwa [Function.comp_apply,hi]⟩
  exact fun i j hi hj => (he _ hi).trans (he _ hj).symm

end XY.Square.Shore
