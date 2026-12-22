module

public import XXZ.WeldMenu

/-!
# Removing the free edges by arbitrarily many reflections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

namespace Menu

variable {M : Menu X} {C : ℝ} {f : Trial X}

theorem bulk (hf : f.Fits h) (ha : f.Meets M.rows) (hh : 2 ≤ h)
    (P : Trial X → ℕ → Prop) (hp : P f h)
    (hj : ∀ {g : Trial X} {n}, P g n → ∀ hg : g.Fits n, 2 ≤ n → P (Trial.join hg) (2*n))
    (bound : ∀ {g : Trial X} {n}, P g n → g.Fits n → g.Meets M.rows → 2 ≤ n →
      M.center g n ≤ C * (n+2)) :
    M.score f h ≤ C * h := by
  have grow (k : ℕ) : ∃ g : Trial X, ∃ n : ℕ, P g n ∧ g.Fits n ∧ g.Meets M.rows ∧
      2 ≤ n ∧ M.rim g 0 1 = M.rim f 0 1 ∧
      M.score g n - C*n = 2^k * (M.score f h - C*h) := by
    induction k with
    | zero => exact ⟨f,h,hp,hf,ha,hh,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨g,n,q,hg,hr,hn,e,r⟩ := ih
      refine ⟨Trial.join hg,2*n,hj q hg hn,Trial.join_fits hg,Trial.join_meets hg hr,by omega,?_,?_⟩
      · exact (M.rim_eq hg false (show 0 < n by omega) (show 1 < n by omega) (by decide)).trans e
      rw [M.score_join hg hr hn,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination 2*r
  by_contra! hex
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((C + M.rim f 0 1)/(M.score f h - C*h))
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨g,n,q,hg,hr,hn,e,r⟩ := grow k
  have hv := bound (hj q hg hn) (Trial.join_fits hg) (Trial.join_meets hg hr) (by omega)
  rw [M.center_join hg hr hn,Nat.cast_mul,Nat.cast_ofNat] at hv
  rw [div_lt_iff₀ (sub_pos.mpr hex),← r,score,e] at hk
  linarith only [hk,hv]

end Menu

end XY.Square.Weld
