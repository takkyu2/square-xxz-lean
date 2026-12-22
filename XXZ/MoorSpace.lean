module

public import XXZ.MoorBand

/-!
# The test covers a margin of two lattice steps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable {x y a : Site L} {e : Edge L}

theorem short (h : Spar.near x y) (ho : 2 ∣ L+3) (i : Fin N) :
    ∃ v, Tide.shift (i,x) v = (i,y) ∧ ∀ d, |v d| ≤ 1 := by
  rcases h with rfl|⟨e,hx,hy⟩
  · exact ⟨0,Tide.shift_zero _,by simp⟩
  have hs : x = y ∨ Tide.Can ho (i,x) (i,y) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact .inl rfl
    · exact .inr (Tide.lateral ho i e).1
    · exact .inr (Tide.lateral ho i e).2
    exact .inl rfl
  rcases hs with rfl|⟨v,hv⟩
  · exact ⟨0,Tide.shift_zero _,by simp⟩
  exact ⟨v,hv.loc,hv.small⟩

theorem nearby (hp : Sleet.Fits p n B) (hn : 0 < n) (hb : 2 ≤ B)
    (hx : Spar.near x a) (hy : Spar.near a y) (i : Fin N) :
    Region.Close p (zone p i x) (zone p i y) := by
  obtain ⟨v,hv,hs⟩ := short hx p.parity i
  obtain ⟨w,hw,ht⟩ := short hy p.parity i
  have he : Tide.box n B (v+w) := by
    intro d
    rw [Pi.add_apply]
    have hh : 2 ≤ Tide.normBound n B d := by
      have hu : (2:ℕ) ≤ n*B := by nlinarith
      cases d <;> simp [Tide.normBound,Tide.rate,hb]
      exact_mod_cast hu
    exact (abs_add_le ..).trans ((add_le_add (hs d) (ht d)).trans hh)
  have hy' := Tide.close_bound hp he (i,x)
  rw [← Tide.shift_add,hv,hw] at hy'
  exact hy'

end XY.Square.Moor
