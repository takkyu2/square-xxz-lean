module

public import XXZ.DawnEvents

/-!
# Many leaves see the common component even for inspections chosen after reading the record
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
  {A : Tags p} {R : b.Blocks → Story L N → Prop} {v : I → p.Blocks}

def risk (B : Chart b p J) (A : Tags p) (R : b.Blocks → Story L N → Prop)
    (v : I → p.Blocks) (l : ℕ) (u : Story L N) :=
  ∃ k : I → J, (∀ i, B.ok (v i) (k i)) ∧ (Fintype.card I:ℝ)*l/2 ≤
    ∑ i, losses b R u (A u (v i)) (B.cells (v i) (k i))

theorem risk_bound [Nonempty J] (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (hl : 1 ≤ l)
    (ha : 20000 ≤ a) (ht : Test R W Z a B l A) (hv : Separate p v)
    (hh : Real.log (Fintype.card J) ≤ 4096*((l:ℝ)-1)) :
    event W (risk B A R v l) ≤ Z * Real.exp (-(100*(Fintype.card I:ℝ)*l)) := by
  let n : ℝ := Fintype.card I
  let E := fun (k : I → J) (u : Story L N) => (∀ i, B.ok (v i) (k i)) ∧ n*l/2 ≤
    ∑ i, losses b R u (A u (v i)) (B.cells (v i) (k i))
  have hp : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have he (k : I → J) : event W (E k) ≤ Z * Real.exp (n*l-5000*n*l) := by
    by_cases hk : ∀ i, B.ok (v i) (k i)
    · refine (ht I v hv k hk).tail hw _ fun u hu => ?_
      have hs : 10000 ≤ slope a l := le_trans (by linarith) (slope_lower (by linarith) hp)
      rw [show 5000*n*l=10000*(n*l/2) by ring]
      exact mul_le_mul hs hu.2 (by positivity) (by linarith)
    simp only [event,E,hk,false_and,ite_false,sum_const_zero]
    positivity
  refine (menu hw (E:=risk B A R v l) (fun _ h => h) he).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hz)
  change n * _ + _ ≤ -(100*n*l)
  nlinarith [mul_le_mul_of_nonneg_left hh hn]

end XY.Square.Dawn
