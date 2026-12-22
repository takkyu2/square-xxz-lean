module

public import XXZ.SailForce

/-!
# Separating two prescribed components at a quarter of the sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem quarter (S : Finset I) (P : I → (X → Bool) → Prop)
    (h : ∀ i ∈ S, ∃ a b : X, a ≠ b ∧ ∀ f : X → Bool, f a = true → f b = false → P i f) :
    ∃ A ⊆ S, S.card ≤ 4*A.card ∧ ∃ f, ∀ i ∈ A, P i f := by
  let D := fun f => S.filter fun i => P i f
  have hh : (S.card:ℝ)*(1/2^2) ≤ uniform (fun f => ((D f).card:ℝ)) := by
    refine Dike.count_mean S D ?_
    intro i hi
    obtain ⟨a,b,hne,he⟩ := h i hi
    refine Dike.pattern {a,b} (by simp [hne]) (fun x => decide (x=a)) ?_
    intro f hf
    exact mem_filter.mpr ⟨hi,he f (by simp [hf a (by simp)]) (by simp [hf b (by simp),hne.symm])⟩
  obtain ⟨f,_,hm⟩ := exists_max_image univ (fun f => (D f).card) univ_nonempty
  have he := uniform_le (f:=fun g => ((D g).card:ℝ)) (g:=fun _ => ((D f).card:ℝ))
    (fun g => Nat.cast_le.mpr (hm g (mem_univ _)))
  rw [uniform_const] at he
  refine ⟨D f,filter_subset ..,?_,f,fun _ hi => (mem_filter.mp hi).2⟩
  exact_mod_cast (by linarith : (S.card:ℝ) ≤ 4*(D f).card)

end XY.Square.Mast
