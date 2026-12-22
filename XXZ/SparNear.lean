module

public import XXZ.SparCross

/-!
# Lifting a spatial displacement of at most one step
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {j k l : ℕ} {a b c w : Site L} {f : Edge L} {r : Fin N}

theorem near.lift (h : near z'.2 z.2) (ho : 2 ∣ L+3) :
    ∃ v : V, (shift z v).2 = z'.2 ∧ ∀ d, |v d| ≤ 1 := by
  rcases h with he|⟨e,hx,hy⟩
  · exact ⟨0,by rw [shift_zero,he],by simp⟩
  by_cases hh : z.2=z'.2
  · exact ⟨0,by rw [shift_zero,hh],by simp⟩
  have ha : Can ho z (z.1,z'.2) := by
    obtain ⟨i,x⟩ := z
    rcases hy with rfl|rfl <;> rcases hx with he|he <;> rw [he]
    · exact (hh he.symm).elim
    · exact (lateral ho i e).1
    · exact (lateral ho i e).2
    exact (hh he.symm).elim
  obtain ⟨v,hv⟩ := ha
  exact ⟨v,by rw [hv.loc],hv.small⟩

theorem near.bound (h : near (visit ho u z l).2 z.2) (hr : Run n B ho u z l)
    (hw : Wide L N n B) (hb : 2 ≤ B) (b : Bool) :
    |drift ho u z l (some b)| < normBound n B (some b) := by
  obtain ⟨v,hv,hs⟩ := h.lift ho
  have he := hr.stay le_rfl (some b)
  simp only [normBound,Tide.rate,Nat.cast_one,one_mul] at he ⊢
  rw [← Tide.shifted ho u z l] at hv
  have he' : drift ho u z l (some b) = v (some b) := by
    have hd : |drift ho u z l (some b)-v (some b)| < (L+3:ℕ) :=
      (abs_sub ..).trans_lt (by have := hs (some b); have := hw.2; omega)
    cases b
    · exact slide_inj (congrArg Prod.fst hv.symm) hd
    exact slide_inj (congrArg Prod.snd hv.symm) hd
  rw [he']
  have := hs (some b)
  omega

end XY.Square.Spar
