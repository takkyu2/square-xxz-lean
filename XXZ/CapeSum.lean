module

public import XXZ.CapeSplit

/-!
# Total flux from marked loops plus three standard tests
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

def load (ho : 2 ∣ L+3) (δ : ℝ) (p : Layout L N) (A : p.Blocks → Prop)
    (f : p.Blocks → Bool) (u : Story L N) (b : Brook.Loop u → Bool) (T : Finset (Brook.Loop u)) :=
  ∑ l ∈ T, amount ho δ p A f u b l

theorem charge_bound (ho : 2 ∣ L+3) (δ : ℝ) (h : Guard q A g u b) :
    |∑ l, Brook.flux ho u δ l (err p (A ∘ s.up) f (b l))| ≤
      load ho δ p (A ∘ s.up) f u b (target q A g u) +
      Brook.full ho u δ (skin q A g fun _ => true) +
      Brook.full ho u δ (skin q A g g) +
      Brook.full ho u δ (gap p f s A g) := by
  have hh := sum_le_sum (s:=univ) fun l _ => split_bound (s:=s) (f:=f) ho δ h l
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  exact (abs_sum_le_sum_abs ..).trans hh

end XY.Square.Cape
