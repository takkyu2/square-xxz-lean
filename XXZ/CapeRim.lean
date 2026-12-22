module

public import XXZ.CapeMiss

/-!
# Two fixed signed tests on the clipped boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cape

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk Bank Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : Brook.Loop u} {A : q.Blocks → Prop} {g : q.Blocks → Bool}
  {f : p.Blocks → Bool} {s : Tower k p q} {b : Brook.Loop u → Bool}

def skin (q : Layout L N) (A : q.Blocks → Prop) (g y : q.Blocks → Bool) : Mark L N → ℝ :=
  Bank.mask (p:=q) (rim q A g) y ∘ loc q

theorem abs_const (ho : 2 ∣ L+3) (δ : ℝ) (l : Brook.Loop u) (c : Bool) :
    |Brook.flux ho u δ l (skin q A g (fun _ => c))| =
      |Brook.flux ho u δ l (skin q A g (fun _ => true))| := by
  cases c
  · refine (abs_neg _).symm.trans ?_
    apply congrArg abs
    rw [Brook.flux,Brook.flux,← Finset.sum_neg_distrib]
    exact sum_congr rfl fun z _ => by
      simp only [skin,Function.comp_apply,Bank.mask]
      split <;> simp [Facet.val]
  rfl

theorem miss_le (ho : 2 ∣ L+3) (h : Guard q A g u b)
    (ht : l ∉ target q A g u) (δ : ℝ) :
    |Brook.flux ho u δ l (err q A g (b l))| ≤
      |Brook.flux ho u δ l (skin q A g fun _ => true)| +
      |Brook.flux ho u δ l (skin q A g g)| := by
  by_cases hn : ∀ z, loopAt u z = l → loc q z ∉ Reef.border q A g
  · rw [void_flux ho h ht hn,abs_zero]
    positivity
  push Not at hn
  obtain ⟨z,hz,hb⟩ := hn
  rw [← abs_const ho δ l (b l),same_flux (G:=fun y =>
    skin q A g (fun _ => b l) y - skin q A g g y) ho δ (l:=l)
    (F:=err q A g (b l)) ?_,flux_sub]
  · exact abs_sub ..
  intro y hy
  by_cases hi : A (loc q y) <;>
    simp [skin,err,Bank.mask,rim,stays ht hz hb hy,hi]

end XY.Square.Cape
