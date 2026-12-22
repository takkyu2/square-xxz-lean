module

public import XXZ.HarborKeep

/-!
# Counting usable inspection cells in disjoint subtrees
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {k : I → J} {x : I → p.Blocks}
  {R : b.Blocks → Story L N → Prop} {A : Tags p} {m e : ℝ}

def keep (B : Chart b p J) (A : Tags p) (R : b.Blocks → Story L N → Prop)
    (m e : ℝ) (u : Story L N) (x : I → p.Blocks) (k : I → J) :=
  univ.biUnion fun i => (B.cells (x i) (k i)).filter (useful A R m e (x i) u)

def deficit (B : Chart b p J) (A : Tags p) (R : b.Blocks → Story L N → Prop)
    (m e : ℝ) (x : I → p.Blocks) (l : ℕ) (u : Story L N) :=
  risk B A R x l u ∨ (Fintype.card I:ℝ)/4 ≤ num univ (fun i => fault m e A (x i)) u

omit [Fintype J] in
theorem keep_card (hs : Samples B l) (hv : Dawn.Separate p x)
    (hk : ∀ i, B.ok (x i) (k i)) (hh : ¬deficit B A R m e x l u) :
    ((Fintype.card I:ℝ)*l/2)/2 ≤ (keep B A R m e u x k).card := by
  have hd : (Set.univ : Set I).PairwiseDisjoint fun i =>
      (B.cells (x i) (k i)).filter (useful A R m e (x i) u) :=
    fun i _ j _ hn => (hs.apart (hk i) (hk j) (hv hn)).mono (filter_subset ..) (filter_subset ..)
  rw [keep,card_biUnion (by simpa only [coe_univ] using hd),Nat.cast_sum]
  obtain ⟨hn,hb⟩ := not_or.mp hh
  have hl : ¬(Fintype.card I:ℝ)*l/2 ≤
      ∑ i, losses b R u (A u (x i)) (B.cells (x i) (k i)) :=
    fun h => hn ⟨k,hk,h⟩
  have h₁ := sum_le_sum (s:=univ) fun i _ =>
    useful_size (A:=A) (R:=R) (m:=m) (e:=e) (B.cells (x i) (k i)) u (x i)
  simp only [sum_add_distrib,hs.card (hk _),sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at h₁
  unfold num at hb
  linarith only [h₁,lt_of_not_ge hl,mul_le_mul_of_nonneg_left ((lt_of_not_ge hb).le) (Nat.cast_nonneg l)]

end XY.Square.Harbor
