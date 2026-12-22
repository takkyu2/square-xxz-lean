module

public import XXZ.SparNear

/-!
# Every intermediate lifted time is crossed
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

def between (a b c : ℤ) := (a ≤ c ∧ c < b) ∨ (b ≤ c ∧ c < a)

theorem crossing (f : ℕ → ℤ) (hf : ∀ j, |f (j+1)-f j| ≤ 1)
    {c : ℤ} (hc : between (f 0) (f l) c) :
    ∃ j < l, (f j = c ∧ f (j+1) = c+1) ∨ (f j = c+1 ∧ f (j+1) = c) := by
  induction l with
  | zero => unfold between at hc;omega
  | succ l ih =>
    by_cases h : between (f 0) (f l) c
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j,by omega,he⟩
    refine ⟨l,by omega,?_⟩
    have := abs_le.mp (hf l)
    unfold between at *
    omega

theorem stuck.interval (hs : stuck ho u z l) (hn : 3 ≤ N)
    {v : ℤ} (hv : between 0 (drift ho u z l none) v) :
    ∀ e, u (Tide.slide z.1 v) = some (e,true) → ¬incident e z.2 := by
  let f := fun j => drift ho u z j none
  have hk (j : ℕ) : |f (j+1)-f j| ≤ 1 := by
    simp only [f,drift_succ,Pi.add_apply,add_sub_cancel_left]
    exact (Tide.hop ho u (visit ho u z j)).small _
  obtain ⟨j,hj,he⟩ := crossing f hk (l:=l) (c:=v)
    (by simpa only [f,drift_zero,Pi.zero_apply] using hv)
  have ht (j) : (visit ho u z j).1 = Tide.slide z.1 (f j) := by rw [← Tide.shifted ho u z j]; rfl
  apply hs.cross hj _ hn
  rw [ht,ht]
  unfold vertical
  rw [← tick_one,slide_add]
  rcases he with h|h <;> rw [h.1,h.2]
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

end XY.Square.Spar
