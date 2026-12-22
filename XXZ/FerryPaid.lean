module

public import XXZ.FerryCost

/-!
# First passage or a closed stretch balances every local debt
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {F K : Mark L N → ℝ} {l : ℕ}

theorem later (hw : Wide L N n B) (hn : 0 < n) (hb : 0 < B)
    (hd : 0 ≤ δ) (ht : (n:ℝ)*δ ≤ 2) (hk : ∀ z, 0 ≤ K z) (hf : |F z| ≤ 2)
    (he : ∀ i, Tide.box n B (drift ho u z i) → F (visit ho u z i) = F z)
    (hv : ∀ l, Run n B ho u z l → 8*(B:ℝ) ≤ value ho u z l K) :
    Tide.Safe (Coil.forward ho u) (debt ho δ F K) z := by
  by_cases hh : ∃ i, Tide.hits n B (drift ho u z i)
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨l,_,hl⟩ := Tide.first hi
    refine ⟨l,hl.positive hn hb,paid (fun i h => he i (hl.stay h.le)) ?_⟩
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hx := mul_le_mul (time_bound hn hb hd ht hl) hf (abs_nonneg _) (by positivity)
    exact hx.trans (by linarith [hv l hl])
  obtain ⟨l,hl,hi⟩ := revisit ho u z
  have ha (i) : ¬Tide.hits n B (drift ho u z i) := fun h => hh ⟨i,h⟩
  have hx (i) : Tide.box n B (drift ho u z i) := fun d => (lt_of_not_ge
    (fun h => ha i ⟨d,h⟩)).le
  refine ⟨l,hl,paid (fun i _ => he i (hx i)) ?_⟩
  rw [Tide.closed hw hi (ha l) δ,zero_mul]
  exact value_nn ho u z l hk

end XY.Square.Ferry
