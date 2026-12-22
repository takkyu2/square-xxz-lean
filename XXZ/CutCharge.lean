module

public import XXZ.CutWitness

/-!
# Any macroscopic crossing pays the quota on all but thirteen shells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

def pays (P : Point → Prop) (j : ℕ) (o : Point) (m : ℕ) :=
  ∀ x, radius o x = m * len j → Clear P j x

theorem Clear.two (h : Clear P (j+1) o) (hn : n < fan j) (hm : m < fan j)
    (ha : ¬pays P j o n) (hb : ¬pays P j o m) : m ≤ n+6 := by
  unfold pays at ha hb
  push Not at ha hb
  obtain ⟨u,hu,h₁⟩ := ha
  obtain ⟨v,hv,h₂⟩ := hb
  have he : len (j+1) = fan j * len j := (mul_comm ..)
  have hh : radius u v ≤ 6*len j := by
    by_contra! hk
    exact (h.sparse (u:=u) (v:=v) (separate.mpr ⟨⟨by rw [hu,he]; gcongr,
      by rw [hv,he]; gcongr⟩,hk⟩)).elim h₁ h₂
  apply le_of_mul_le_mul_right _ (wide.pos j)
  rw [Nat.add_mul,← hv,← hu]
  exact (tri o u v).trans (Nat.add_le_add_left hh _)

theorem Clear.count (h : Clear P (j+1) o) :
    fan j - 13 ≤ ((range (fan j)).filter (pays P j o)).card := by
  let T := (range (fan j)).filter (fun i => ¬pays P j o i)
  have hh : T.card ≤ 13 := by
    rcases T.eq_empty_or_nonempty with he|⟨k,hk⟩
    · simp [he]
    obtain ⟨hk',hk⟩ := mem_filter.mp hk
    have hs : T ⊆ Icc (k-6) (k+6) := by
      intro i hi
      obtain ⟨hi',hi⟩ := mem_filter.mp hi
      have := h.two (mem_range.mp hi') (mem_range.mp hk') hi hk
      have := h.two (mem_range.mp hk') (mem_range.mp hi') hk hi
      rw [mem_Icc]; omega
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  have he := card_filter_add_card_filter_not (s:=range (fan j)) (pays P j o)
  rw [card_range] at he
  unfold T at hh
  omega

def quota : ℕ → ℕ
  | 0 => 1
  | j+1 => (fan j-13) * quota j

theorem Clear.cost (h : Clear P j o) (ht : Travel P o y n) (hy : len j ≤ radius o y) :
    quota j ≤ n := by
  induction j generalizing o y n with
  | zero =>
    cases ht with
    | rest => rw [diagonal] at hy; exact (by decide : ¬len 0 ≤ 0).elim hy
    | move _ _ => rw [h.fee,quota]; omega
  | succ j ih =>
    have he : len (j+1) = fan j * len j := (mul_comm ..)
    rw [he] at hy
    have hs := ht.rings (f:=fun i => if pays P j o i then quota j else 0) hy (by
      intro i _ u v a hu hv ha
      split
      · rename_i hp
        exact ih (hp u hu) ha hv
      exact Nat.zero_le _)
    rw [← sum_filter,sum_const,smul_eq_mul] at hs
    rw [quota]
    exact (Nat.mul_le_mul_right _ h.count).trans hs

end XY.Square.Cut
