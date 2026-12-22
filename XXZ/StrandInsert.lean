module

public import XXZ.StrandNorm

/-!
# Bringing a local insertion through a product at quadratic total cost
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

def Bounded (U : Op X) (v : Wave X) (r : ℝ) (n : ℕ) :=
  ∀ {j A}, Run U j A → j ≤ n → len (A *ᵥ v) ≤ r^j

def Dressed (U : Op X) (v : Wave X) (r : ℝ) (N n : ℕ) :=
  ∀ {k a A}, Trail U n k a A → k+n ≤ N+4 → len (A *ᵥ v) ≤ a*2^k*r^n

theorem insert_le (hr : Rules U H C δ) (hs : 0 ≤ r) (hq : 4*(N+4:ℝ)^2*δ ≤ r)
    (hN : m ≤ N) (hb : Bounded U v r m)
    (ih : ∀ l < m, Dressed U v r N l) (h : Trail U n k a A)
    (hw : Run U j₀ W) (hm : j₀+n = m) (hk : k+m ≤ N+4) :
    len ((W*A) *ᵥ v) ≤ a*2^k*r^m := by
  induction h generalizing W j₀ with
  | one =>
    simp only [Nat.add_zero] at hm
    rw [mul_one,pow_zero,one_mul,one_mul,← hm]
    exact hb hw hm.le
  | zero =>
    rw [mul_zero,zero_mulVec,len_zero,zero_mul,zero_mul]
  | step ha _ ig =>
    rw [← mul_assoc]
    exact ig (hw.right ha) (by omega) hk
  | add _ _ ig it =>
    rw [mul_add,add_mulVec,add_mul,add_mul]
    exact (len_add ..).trans (add_le_add (ig hw hm hk) (it hw hm hk))
  | bound _ hu ig =>
    exact (ig hw hm hk).trans (by gcongr)
  | @put n k t a b A B ha hg ig =>
    have ht := ig hw hm (by omega)
    have he := len_mul ha.le ht
    cases j₀ with
    | zero =>
      cases hw
      rw [one_mul]
      simp only [one_mul,mulVec_mulVec] at he ⊢
      apply he.trans
      rw [pow_add]
      have h₁ := ha.nn
      have h₂ := hg.nn
      have h₃ : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
      exact (show _ = a*b*(1*2^k)*r^m by ring).trans_le (by gcongr)
    | succ j =>
      have h₁ := (hw.exchange hr ha).mul hg
      have h₂ := ih (j+n) (by omega) h₁ (by omega)
      have h₃ : 4*(j+1:ℝ)*t*δ ≤ r := by
        have hj : (j+1:ℝ) ≤ N+4 := by exact_mod_cast (show j+1 ≤ N+4 by omega)
        have ht' : (t:ℝ) ≤ N+4 := by exact_mod_cast (show t ≤ N+4 by omega)
        have hδ := hr.price
        apply le_trans _ hq
        rw [sq,← mul_assoc]
        gcongr
      rw [show W*(A*B) = A*(W*B) + adOp W A * B by unfold adOp; noncomm_ring,add_mulVec]
      rw [mulVec_mulVec] at he
      apply (len_add ..).trans ((add_le_add he h₂).trans ?_)
      rw [show m = j+n+1 by omega]
      exact budget ha.nn hg.nn hs h₃ _ _

theorem dressed (hr : Rules U H C δ) (hs : 0 ≤ r) (hq : 4*(N+4:ℝ)^2*δ ≤ r)
    (hN : n ≤ N) (hb : Bounded U v r n) : Dressed U v r N n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k a A h hk
    have hx (l) (hl : l < n) : Dressed U v r N l := ih l hl (hl.le.trans hN) (fun ha h => hb ha (h.trans hl.le))
    simpa only [one_mul] using insert_le hr hs hq hN hb hx h Run.one (Nat.zero_add _) hk

end XY.Square.Strand
