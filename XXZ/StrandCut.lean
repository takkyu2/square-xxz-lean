module

public import XXZ.StrandInsert

/-!
# Balanced left and right cuts for ground-state expectations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

theorem split_le (hs : 0 ≤ r) (hd : Dressed U v r N m)
    (hm : m ≤ N) (h : Trail U n k a A) (hw : Trail U j₀ l b W) (hj : j₀ ≤ m)
    (hn : j₀+n = m+m) (hk : l+k ≤ 4) :
    ‖ev v (W*A)‖ ≤ b*a*2^(l+k)*r^(m+m) := by
  induction h generalizing W j₀ l b with
  | one =>
    have h₁ : m = 0 := by omega
    subst m
    have h₂ : j₀ = 0 := by omega
    subst j₀
    rw [mul_one,mul_one,add_zero,← br_ev]
    have hh := hd Trail.one (by omega)
    rw [one_mulVec] at hh
    apply (Time.bound ..).trans ((mul_le_mul hh (hd hw (by omega))
      (len_nn _) (by positivity)).trans_eq ?_)
    ring
  | zero => simp [← br_ev]
  | @step n k a A B ha hb ig =>
    rcases hj.eq_or_lt with h₁|h₁
    · subst j₀
      have h₂ : n+1 = m := by omega
      subst m
      have hh := hd hw.adj (by omega)
      have ht := hd (Trail.step ha hb) (by omega)
      rw [← br_ev,← mulVec_mulVec,← show Wᴴᴴ = W from conjTranspose_conjTranspose _,← br_adj]
      apply (Time.bound ..).trans ((mul_le_mul hh ht (len_nn _) (by have := hw.nn; positivity)).trans_eq ?_)
      rw [pow_add (2:ℝ) l k,pow_add]
      ring
    have hi := ig (hw.mul ha.trail) (by omega) (by omega) (by omega)
    simpa only [mul_one,add_zero,mul_assoc] using hi
  | @put n k t a c A B ha hg ig =>
    have hi := ig (hw.mul (ha.trail U)) (by omega) (by omega) (by omega)
    simpa only [add_zero,mul_assoc,add_assoc] using hi
  | add _ _ ig it =>
    rw [mul_add,ev_add,mul_add,add_mul,add_mul]
    exact (norm_add_le ..).trans (add_le_add (ig hw hj hn hk) (it hw hj hn hk))
  | bound _ ha ig =>
    have h₁ := hw.nn
    exact (ig hw hj hn hk).trans (by gcongr)

theorem expectation (hs : 0 ≤ r) (hd : Dressed U v r N m)
    (hm : m ≤ N) (h : Trail U (m+m) 4 a A) :
    ‖ev v A‖ ≤ a*16*r^(m+m) := by
  have he := split_le hs hd hm h Trail.one (by omega) (by omega) (by omega)
  norm_num at he
  exact he

end XY.Square.Strand
