module

public import XXZ.FrostGate

/-!
# Thermal bound for an arbitrary sequence of step fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

variable {V f : Field (Site L)} {ι : Type} [Fintype ι]

def Cap (t K : ℝ) (V f : Field (Site L)) (a : ℝ) :=
  ∀ v, mass v = 1 → (ev v (drift t K V f)).re ≤ top t K L + a

theorem Cap.growth (h : Cap t K V f a) (hb : 0 < β) (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖gate t K (dt n * β) V f‖ ≤ Real.exp (dt n * β * (top t K L + a + ε)) := by
  simp_rw [mul_assoc (dt _) β]
  refine eventually_norm (X:=Site L) (a:=β*(top t K L+a)) (c:=β*(top t K L+a+ε))
    (f:=fun x => gate t K (x*β) V f) (gate_derivative t K β V f) (by simp [gate_zero])
    ?_ (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) hb)
  intro v hv
  rw [ev_smul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (h v hv) hb.le

variable [NeZero n]
def amount (δ : ℝ) (V f : Fin n → Field (Site L)) (v : Crown.Film L n) :=
  ∑ i, (δ*V i (v i) + (f i (v i)-f i (v (i+1))))

theorem tilted_sum (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (V f : Fin n → Field (Site L)) (b : Fin n → ℝ)
    (h : ∀ i, ‖gate t K β (V i) (f i)‖ ≤ Real.exp (β * (top t K L + b i))) :
    ∑ v, Facet.cycle t K β v * Real.exp (amount β V f v) ≤
      Crown.moment t K 0 (n*β) L * Real.exp (volume L + β * ∑ i, b i) := by
  let F := fun i => gate t K β (V i) (f i)
  have he := ring_bound F (fun i => β * (top t K L + b i)) h
  have heq (v : Crown.Film L n) : ∏ i, F i (v i) (v (i+1)) =
      ((Facet.cycle t K β v * Real.exp (amount β V f v) : ℝ) : ℂ) := by
    simp only [F,gate_entry,Facet.cycle,amount,Real.exp_sum,Complex.ofReal_mul,
      Complex.ofReal_prod,Facet.slice_cast ht hk hb.le,Finset.prod_mul_distrib]
  simp only [heq,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at he
  refine ((le_abs_self _).trans he).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_add,← mul_assoc β,mul_comm β (n:ℝ)]
  exact estimate t K L (mul_pos (by exact_mod_cast NeZero.pos n) hb)

end XY.Square.Frost
