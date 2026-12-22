module

public import XXZ.KiteOdds

/-!
# Reflection invariant families of subregion tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {D : Type} [Fintype D] {F : I → Y → X} {m e : ℝ}

omit [Fintype I] in
theorem reflect (w : X → X) (hw : Function.Involutive w)
    (hh : ∀ i, ∃ j, ∃ k : Equiv.Perm Y, w ∘ F i = F j ∘ k) (a : ℝ)
    (f : X → Bool) :
    fails F a (f ∘ w) ↔ fails F a f := by
  have he (g : X → Bool) (h : fails F a (g ∘ w)) : fails F a g := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,k,hk⟩ := hh i
    have hv : magnet ((g ∘ w) ∘ F i) = magnet (g ∘ F j) := by
      rw [Function.comp_assoc,hk,← Function.comp_assoc]
      exact uniform_comp (fun x => Facet.val ((g ∘ F j) x)) k
    have hp : magnet (g ∘ w) = magnet g :=
      uniform_comp (fun x => Facet.val (g x)) hw.toPerm
    refine ⟨j,?_⟩
    rwa [gap,hv,hp] at hi
  exact ⟨he f,fun hf => he _ (by simpa only [Function.comp_assoc,hw.comp_self,Function.comp_id] using hf)⟩

theorem rev {r m : ℕ} (h : m = 2*r) (i : Fin 2) (j : Fin r) :
    (slot h (i,j)).rev = slot h (i.rev,j.rev) := by
  apply Fin.ext
  fin_cases i <;> simp [Fin.val_rev,slot_val] <;> omega

end XY.Square.Kite
