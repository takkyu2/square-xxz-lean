module

public import XXZ.DawnSample

/-!
# Exponential tests for missing tags in a selected family
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {W : Story L N → ℝ}
  {A : Tags p} {D : Tags q} {F : Tags r} {m e : ℝ}

def Separate (p : Layout L N) (v : I → p.Blocks) :=
  Pairwise fun i j => ¬meet p (v i) (v j)

omit [Fintype I] in
theorem Separate.inj {v : I → p.Blocks} (h : Separate p v) : Function.Injective v := by
  intro i j he
  by_contra hn
  exact h hn (by rw [he]; exact meet_self ..)

def Miss (b : Layout L N) (R : b.Blocks → Story L N → Prop) (u : Story L N)
    (a : Component u) (j : b.Blocks) :=
  ¬ (R j u ∧ ∃ z, loc b z = j ∧ atMark u z = a)

def losses (b : Layout L N) (R : b.Blocks → Story L N → Prop) (u : Story L N)
    (a : Component u) (T : Finset b.Blocks) : ℝ :=
  ∑ j ∈ T, if Miss b R u a j then (1:ℝ) else 0

def Test (R : b.Blocks → Story L N → Prop) (W : Story L N → ℝ) (Z a : ℝ)
    (B : Chart b p J) (l : ℕ) (A : Tags p) :=
  ∀ (I : Type) [Fintype I] (v : I → p.Blocks) (_ : Separate p v) (k : I → J),
    (∀ i, B.ok (v i) (k i)) → Cost W Z ((Fintype.card I:ℝ)*l)
      (fun u => slope a l * ∑ i, losses b R u (A u (v i)) (B.cells (v i) (k i)))

theorem count_cost {E : I → X → Prop} (hz : 0 ≤ Z) (hs : 0 ≤ s)
    (he : Rare w Z s E) :
    Cost w Z (Fintype.card I) (fun x => s*num univ E x) := by
  refine le_trans (he.exponential hz hs _) (mul_le_mul_of_nonneg_left ?_ hz)
  rw [card_univ,show (Fintype.card I:ℝ) = Fintype.card I * (1:ℝ) by rw [mul_one],
    Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  linarith [Real.add_one_le_exp 1]

theorem first_test {R : p.Blocks → Story L N → Prop} (hw : ∀ x, 0 ≤ W x)
    (hz : 0 ≤ Z) (ha : 1 ≤ a) (hm : e < m)
    (hf : Rare W Z (8*a) (fault m e A)) (hr : Rare W Z (8*a) (fun i u => ¬ R i u)) :
    Test R W Z a (seed p) 1 A := by
  intro I _ v hv k _
  have hu := hf.either hr hw hz (by linarith)
  have he : a ≤ 8*a/2 - 2*Real.log 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := Region.rename hw (hu.restrict hw hz he (fun _ _ hu => hu)) hv.inj
  simp only [Nat.cast_one,mul_one,slope,show (2:ℝ)-1=1 by norm_num,div_one]
  refine (count_cost hz (by linarith) ht).le hw fun u => ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by linarith)
  simp only [losses,seed,sum_singleton]
  split
  · rename_i hn
    split
    · exact le_rfl
    rename_i h
    have hx := not_or.mp h
    exact (hn ⟨not_not.mp hx.2,(not_not.mp hx.1).exists_mark hm⟩).elim
  split <;> norm_num

end XY.Square.Dawn
