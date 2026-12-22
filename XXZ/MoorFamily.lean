module

public import XXZ.MoorScope

/-!
# Joint exponential bound in disjoint neighborhoods
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



omit [Fintype I] in
theorem watches {x : I → p.Blocks} (T : I → Times N)
    (hv : Dawn.Separate p x) (i : Fin N) :
    (Set.univ : Set I).PairwiseDisjoint fun j => watch p (x j) (T j) i := by
  intro j _ k _ hn
  apply disjoint_left.mpr
  intro m hm hk
  exact hv hn ⟨_,(watch_mem.mp hm).2,(watch_mem.mp hk).2⟩

theorem family (hw : Gale.law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (hs : 0 ≤ s) {x : I → p.Blocks} (hv : Dawn.Separate p x)
    (T : I → Times N)
    (hc : ∀ j, 2*(Real.exp s-1) * intensity t K δ (watch p (x j) (T j)) ≤ C) (r : ℝ) :
    event (Crown.weight t K δ)
      (fun u => ∀ j, r ≤ Crown.hits (watch p (x j) (T j)) u) ≤
      Z * Real.exp ((Fintype.card I:ℝ)*(C-s*r)) := by
  have he := watches T hv
  have hp := Gale.random hw ht hk hd (join fun j => watch p (x j) (T j)) hs
  have ht' : ∀ u : Story L N, 0 ≤ Crown.weight t K δ u :=
    fun u => (Crown.weight_pos ht hk hd u).le
  have hi := sum_le_sum (s:=univ) (fun i _ => hc i)
  rw [← Finset.mul_sum,← add_intensity _ _ _ he,sum_const,card_univ,nsmul_eq_mul] at hi
  rw [mul_sub,mul_left_comm _ s r]
  refine (hp.raise (hw.nn ht hk hd) hi).tail ht' _ fun u hu => ?_
  rw [add_hits u he]
  apply mul_le_mul_of_nonneg_left _ hs
  simpa using sum_le_sum (s:=univ) fun j _ => hu j

end XY.Square.Moor
