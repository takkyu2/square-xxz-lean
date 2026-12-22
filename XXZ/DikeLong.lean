module

public import XXZ.DikeMean

/-!
# Selecting one visited block and excluding all neighbors of a distant witness
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (p : Layout L N) (S : Finset p.Blocks) (u : Story L N)

def long := univ.filter fun r : Brook.Loop u =>
  ∃ x y : Mark L N, loopAt u x = r ∧ loopAt u y = r ∧
    loc p x ∈ S ∧ ¬Region.Close p (loc p x) (loc p y)

def chosen (f : p.Blocks → Bool) := S.filter (fun i => f i = true)

def detected (f : p.Blocks → Bool) :=
  Shoal.marked u (announce p (chosen p S f))

theorem chance {r : Brook.Loop u} (hr : r ∈ long p S u) :
    1/(2:ℝ)^28 ≤ odds (fun f => r ∈ detected p S u f) := by
  obtain ⟨x,y,hx,hy,hs,hn⟩ := (mem_filter.mp hr).2
  let A := around p {loc p y}
  have ha : (insert (loc p x) A).card ≤ 28 := by
    refine (card_insert_le ..).trans ?_
    have hb : A.card ≤ 27 := by simpa using around_size p {loc p y}
    omega
  refine pattern _ ha (fun i => decide (i = loc p x)) ?_
  intro f hf
  refine mem_filter.mpr ⟨mem_univ _,⟨x,hx,(low p _).mpr ?_⟩,⟨y,hy,(high p _).mpr ?_⟩⟩
  · exact mem_filter.mpr ⟨hs,by simp [hf _ (mem_insert_self _ _)]⟩
  rintro ⟨i,hi,he⟩
  have hh : i ∈ A := (around_mem p _).mpr ⟨_,mem_singleton_self _,he.swap⟩
  have h₁ := (mem_filter.mp hi).2
  have h₂ := hf i (mem_insert_of_mem hh)
  have h₃ : i = loc p x := of_decide_eq_true (h₂.symm.trans h₁)
  subst i
  exact hn he.swap

end XY.Square.Dike
