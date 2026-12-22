module

public import XXZ.SwapProxy

/-!
# Action bounds along paths with arbitrary repetitions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}
  {σ τ : Config (Site L)} {T : Finset (Site L)} {q : ℝ}

inductive Chain {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop where
  | stop {n : ℕ} (u : X) : Chain R n u u
  | put {n : ℕ} {u v w : X} : R u v → Chain R n v w → Chain R (n+1) u w

variable {X : Type} {R : X → X → Prop} {u v w : X}

theorem Chain.increase (hr : Chain R n u v) (h : n ≤ m) : Chain R m u v := by
  induction hr generalizing m with
  | stop => exact .stop _
  | put hab _ ih =>
    obtain _|m := m
    · omega
    exact .put hab (ih (by omega))

theorem Chain.cat (hr : Chain R n u v) (hs : Chain R m v w) : Chain R (n+m) u w := by
  induction hr with
  | stop => exact hs.increase (by omega)
  | put hab _ ih =>
    rw [show _+1+m = _+m+1 from Nat.succ_add ..]
    exact .put hab (ih hs)

theorem Chain.map {Y : Type} (hr : Chain R n u v) (g : X → Y) {S : Y → Y → Prop}
    (hs : ∀ i j, R i j → Chain S m (g i) (g j)) :
    Chain S (n*m) (g u) (g v) := by
  induction hr with
  | stop => exact .stop _
  | @put n a b c hab _ ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact (hs _ _ hab).cat ih

theorem Chain.tree (hr : Chain R n u v) (g : X → ℝ) :
    ∃ U : Finset (X × X), U.card ≤ n ∧ (∀ e ∈ U, R e.1 e.2) ∧
      ∀ i : X, i = u ∨ (∃ e ∈ U, e.1 = i) → |g i - g v| ≤ ∑ e ∈ U, |g e.1 - g e.2| := by
  induction hr with
  | stop => exact ⟨∅,by simp⟩
  | @put n a b c hab _ ih =>
    obtain ⟨U,hU,hR,hg⟩ := ih
    by_cases ha : ∃ e ∈ U, e.1 = a
    · refine ⟨U,by omega,hR,fun i hi => hg i (Or.inr ?_)⟩
      rcases hi with rfl|hi
      · exact ha
      exact hi
    have hn : (a,b) ∉ U := fun h => ha ⟨_,h,rfl⟩
    refine ⟨insert (a,b) U,by rw [card_insert_of_notMem hn]; omega,?_,?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl|h
      · exact hab
      exact hR e h
    intro i hi
    rw [sum_insert hn]
    have he : i = a ∨ ∃ e ∈ U, e.1 = i := by
      rcases hi with h|⟨e,he,hi⟩
      · exact Or.inl h
      rcases mem_insert.mp he with rfl|he
      · exact Or.inl hi.symm
      exact Or.inr ⟨e,he,hi⟩
    rcases he with rfl|hl
    · exact (abs_sub_le _ (g b) _).trans (add_le_add le_rfl (hg b (Or.inl rfl)))
    exact (hg i (Or.inr hl)).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem Chain.squared (hr : Chain R n u v) (g : X → ℝ) {I : Finset (X × X)}
    (hI : ∀ i j, R i j → (i,j) ∈ I) :
    (g u-g v)^2 ≤ (n:ℝ) * ∑ e ∈ I, (g e.1-g e.2)^2 := by
  obtain ⟨U,hn,hU,he⟩ := hr.tree g
  have hm := pow_le_pow_left₀ (abs_nonneg _) (he u (Or.inl rfl)) 2
  rw [sq_abs] at hm
  have hs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun i => |g i.1 - g i.2|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at hs
  apply (hm.trans hs).trans
  exact mul_le_mul (by exact_mod_cast hn) (sum_le_sum_of_subset_of_nonneg
    (fun i hi => hI _ _ (hU i hi)) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end XY.Square.SwapTail
