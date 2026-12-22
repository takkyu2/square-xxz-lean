module

public import XXZ.MastRaid

/-!
# Paying for the choice of a subfamily
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

def charge (s : ℝ) := 4*729*(s+1)

theorem cut (hs : 0 ≤ s) (h : ∀ A, Dawn.free M.r A →
    event M.weight (seize M A) ≤ M.norm*Real.exp (-(charge s*A.card))) :
    Rare M.weight M.norm s (lost M) := by
  intro U
  obtain ⟨S,ht,hf,hc⟩ := Dawn.pack M.r U
  let J := S.powerset.filter fun A => S.card ≤ 4*A.card
  have hj : (J.card:ℝ) ≤ Real.exp U.card := by
    have he := Bay.selections S (by norm_num : (0:ℝ) ≤ 1)
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,one_mul] at he
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (he.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr (card_le_card ht))))
  refine le_trans (Dawn.events (J:=↥J) (F:=fun A => seize M A.val) (a:=M.norm*
    Real.exp (-(s+1)*U.card)) M.hw ?_ ?_) ?_
  · intro u hu
    have hl (i) (hi : i ∈ S) := hu i (ht hi)
    obtain ⟨A,hA,hc',g,hg⟩ := Mast.choose hl
    exact ⟨⟨A,mem_filter.mpr ⟨mem_powerset.mpr hA,hc'⟩⟩,
      raid (fun i hi => (hl i (hA hi)).1) hg⟩
  · intro A
    obtain ⟨hh,hc'⟩ := mem_filter.mp A.property
    have hA := mem_powerset.mp hh
    refine (h _ (fun i hi j hj => hf i (hA hi) j (hA hj))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) M.hz)
    have hh' : (U.card:ℝ) ≤ 729*(4*A.val.card) := by
      exact_mod_cast hc.trans (Nat.mul_le_mul_left _ hc')
    unfold charge
    linarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ s+1 by positivity)]
  rw [Fintype.card_coe]
  have := M.hz
  exact (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq (by
    rw [mul_left_comm,← Real.exp_add]; congr 2; ring)

end XY.Square.Mast
