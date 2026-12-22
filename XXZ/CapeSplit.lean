module

public import XXZ.CapeRim

/-!
# Individual flux decomposition on a clipped footprint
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

def gap (p : Layout L N) (f : p.Blocks → Bool) (s : Tower k p q) (A : q.Blocks → Prop)
    (g : q.Blocks → Bool) : Mark L N → ℝ :=
  Bank.patch (p:=p) (A ∘ s.up) f (g ∘ s.up) ∘ loc p

theorem split_err (ho : 2 ∣ L+3) (δ : ℝ) (l : Brook.Loop u) (c : Bool) :
    Brook.flux ho u δ l (err p (A ∘ s.up) f c) =
      Brook.flux ho u δ l (err q A g c) - Brook.flux ho u δ l (gap p f s A g) := by
  rw [← flux_sub]
  refine same_flux ho δ fun z _ => ?_
  simp only [err,gap,Bank.patch,Reef.defect,Function.comp_apply,s.at_mark]
  split <;> ring

def amount (ho : 2 ∣ L+3) (δ : ℝ) (p : Layout L N) (A : p.Blocks → Prop)
    (f : p.Blocks → Bool) (u : Story L N) (b : Brook.Loop u → Bool) (l : Brook.Loop u) :=
  |Brook.flux ho u δ l (err p A f (b l))|

theorem split_bound (ho : 2 ∣ L+3) (δ : ℝ) (h : Guard q A g u b)
    (l : Brook.Loop u) :
    amount ho δ p (A ∘ s.up) f u b l ≤
      (if l ∈ target q A g u then amount ho δ p (A ∘ s.up) f u b l else 0) +
      |Brook.flux ho u δ l (skin q A g fun _ => true)| +
      |Brook.flux ho u δ l (skin q A g g)| +
      |Brook.flux ho u δ l (gap p f s A g)| := by
  split
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  rename_i hn
  rw [zero_add,amount,split_err (g:=g)]
  exact (abs_sub ..).trans (add_le_add (miss_le ho h hn δ) le_rfl)

end XY.Square.Cape
