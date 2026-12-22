module

public import XXZ.IceLine

/-!
# A joint estimate for loss of dominance or failure of continuation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

def tests (q : ℕ) := (Fintype.card (Dir × Fin (q+1)):ℝ)

theorem tests_pos (q : ℕ) : 0 < tests q := by unfold tests; positivity

theorem fee_cost {q : ℕ} (hs : 128*(tests q+2) ≤ s) :
    0 ≤ s ∧ 0 ≤ s/2 - 2*Real.log 2 ∧
      s/(64*tests q) ≤ fee s / tests q - Real.log 2 := by
  have hp := tests_pos q
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨by linarith,by linarith,?_⟩
  rw [div_mul_eq_div_div,le_sub_iff_add_le,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  unfold fee
  nlinarith

variable {B n q r : ℕ} [NeZero B] [NeZero n] [NeZero q] {m e : ℝ} {p : Layout L N}

def trouble (n B : ℕ) [NeZero n] [NeZero B] (m e : ℝ) (p : Layout L N) (i : p.Blocks)
    (u : Story L N) := ¬Clear n B m e (pin p i) u

theorem all_clear (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hs : 128*(tests q+2) ≤ s) (hp : Precision m e)
    (hf : p.Tails t K β m e s) (h : Fits p n B) (he : B = q*r)
    (hm : 1/(q:ℝ)+2*e < m) :
    Rare (Crown.weight t K β) (Crown.moment t K 0 (N*β) L)
      (s/(64*tests q)) (trouble n B m e p) := by
  obtain ⟨h₁,h₂,h₃⟩ := fee_cost hs
  have h₄ : 0 ≤ fee s := by
    have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hp' := tests_pos q
    have : 0 ≤ s/(64*tests q) := by positivity
    have hx : 0*tests q ≤ fee s := (le_div_iff₀ hp').mp (by linarith)
    simpa using hx
  have hw (u : Story L N) := (Crown.weight_pos ht hk hb u).le
  have hz := (Crown.moment_pos t K 0 (N*β) L).le
  refine (cover (H:=trouble n B m e p) hw hz h₄
    (fun j => label ht hk hb h₁ h₂ hp hf h (test L N n r q j)) ?_).restrict hw hz h₃
      (fun _ _ hu => hu)
  intro i u hu
  by_contra! hno
  exact hu (succession he hm _ _ (fun j => not_not.mp (hno j)))

end XY.Square.Ice
