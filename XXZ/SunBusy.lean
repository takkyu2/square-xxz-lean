module

public import XXZ.SunList

/-!
# A polynomial cap on the number of candidates per cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def choices (B : ℕ) := (B^4+1)*B^2

def busy (p : Layout L N) (B : ℕ) (j : p.Blocks) (u : Story L N) :=
  B^4 < count p j u

theorem cover {j : p.Blocks} {z : Mark L N} (hp : Sleet.Fits p n B)
    (hx : loc p z = j) (hu : ¬busy p B j u) :
    ∃ i : Fin (choices B), atMark u (point p j (Region.turns u) i) = atMark u z ∧
      loopAt u (point p j (Region.turns u) i) = loopAt u z := by
  have hh : count p j (Region.turns u) ≤ B^4 := (count_turns p j u).trans (not_lt.mp hu)
  obtain ⟨i,hi⟩ := list_full hx (Region.turns u) (M:=choices B)
    ((probes_size hp j _).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hh)))
  exact ⟨i,same_record hi,hi⟩

def totalRate (K : ℝ) := 32*(Real.exp 1-1)*K

theorem high (hw : Gale.law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (hs : 0 ≤ s) (hp : Sleet.Fits p n B) (hh : (n:ℝ)*δ ≤ 2)
    (hb : 1 ≤ (B:ℝ)) (hl : 729*s + totalRate K ≤ B) :
    Rare (Crown.weight t K δ) Z s (busy p B) := by
  have hK := lt_trans (by positivity : 0 < 2*t) hk
  apply Dawn.Safe.rare _ (fun u => (Crown.weight_pos ht hk hd u).le) (hw.nn ht hk hd) hs
  intro I _ x hv
  have hc (i : I) :
      2*(Real.exp 1-1)*intensity t K δ (watch p (x i) (allTimes p (x i))) ≤
      totalRate K * B^3 := by
    have he : 0 ≤ Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    refine (mul_le_mul_of_nonneg_left (Gale.price hp (x i) _ ht hk hd) (by positivity)).trans ?_
    rw [all_size hp,Nat.cast_mul,totalRate]
    linarith [mul_le_mul_of_nonneg_right hh (show
      0 ≤ (Real.exp 1-1)*K*B^3 by positivity)]
  have hf := Gale.family hw ht hk hd (by norm_num : (0:ℝ) ≤ 1) hv
    (fun i => allTimes p (x i)) (fun i => all_inside p (x i)) hc ((B:ℝ)^4)
  refine le_trans ?_ (hf.trans ?_)
  · apply event_mono (fun u => (Crown.weight_pos ht hk hd u).le)
    intro u hu i
    rw [Gale.count_eq]
    have hm : B^4 ≤ (marks (watch p (x i) (allTimes p (x i))) u).card := Nat.le_of_lt (hu i)
    exact_mod_cast hm
  apply mul_le_mul_of_nonneg_left _ (hw.nn ht hk hd)
  rw [Real.exp_le_exp,one_mul,← neg_mul,mul_comm (-(729*s))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ B^3 by positivity),
    le_mul_of_one_le_right hs (one_le_pow₀ hb (n:=3))]

end XY.Square.Sun
