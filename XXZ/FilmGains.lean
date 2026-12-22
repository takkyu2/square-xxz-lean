module

public import XXZ.FilmVariational
public import XXZ.FilmPackage

/-!
# Pairwise gains on the two alternating columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Mat d} {ρ : Bool → Mat d}
  {q : U} {V : Bool → Col w → Mat d}


def rise (T : Bool → U → Col w → Mat d) (ρ : Bool → Mat d) (z : Fin n)
    (P : Family n) (s : Bool) (a : Axis) : ℝ :=
  (∑ i : Span w, score T ρ s (dot (0 : Fin 1) (fromIx i) a * dot 0 (toIx i) a)) +
  (∑ i : Fin w, score T ρ s (dot (0 : Fin 2) i a * dot 1 i a)) +
  (∑ b, -score T ρ s (actual w z b a (familyK P s b a) (familyA P s b a)))

theorem gain_score (z : Fin n) (P : Family n) (s : Bool) (j : Weights) :
    ∑ a, j a * rise T ρ z P s a =
      -score T ρ s (interior w j) - score T ρ s (neighbor w j) -
        score T ρ s (rim w z j (familyK P) (familyA P) s) := by
  simp only [score,rise,interior,neighbor,link,rim,unitCost,actual,
    Matrix.mul_smul,trace_sum,trace_neg,trace_smul,smul_eq_mul,mul_add,Finset.mul_sum,mul_neg,
    sum_add_distrib,sum_neg_distrib,neg_neg,sub_eq_add_neg]
  congr 2
  all_goals rw [sum_comm]

def ascent (T : Bool → U → Col w → Mat d) (ρ : Bool → Mat d) (z : Fin n)
    (P : Family n) (a : Axis) : ℝ :=
  rise T ρ z P false a + rise T ρ z P true a

theorem cost_formula (z : Fin n) (P : Family n) (j : Weights) :
    ∑ a, j a * ascent T ρ z P a = -2 * cost T ρ z j (familyK P) (familyA P) := by
  simp only [ascent,mul_add,sum_add_distrib,gain_score]
  unfold score cost average
  ring

structure Gains (w : ℕ) where
  across : Bool → Axis → Span w → ℝ
  along : Bool → Axis → Fin w → ℝ
  outer : Bool → Axis → Bool → ℝ

def Gains.amount (g : Gains w) (n : ℕ) (s : Bool) (a : Axis) : ℝ :=
  (∑ i, debit 1 1 (g.across s a i)) + (∑ i, debit 2 1 (g.along s a i)) +
  (∑ b, (debit n 68 (g.outer s a b) - tol))

def Gains.total (g : Gains w) (n : ℕ) (a : Axis) := g.amount n false a + g.amount n true a

structure Audit (V : Bool → Col w → Mat d) (ρ : Bool → Mat d) (z : Fin n)
    (P : Family n) (g : Gains w) : Prop where
  across : ∀ s a i, g.across s a i ≤ raw V ρ s (dot (0 : Fin 1) (fromIx i) a * dot 0 (toIx i) a)
  along : ∀ s a i, g.along s a i ≤ raw V ρ s (dot (0 : Fin 2) i a * dot 1 i a)
  outer : ∀ s a b, g.outer s a b ≤ -raw V ρ s
    (actual w z b a (familyE P s b a) (familyA P s b a))

variable {P : Family n} {z : Fin n} {g : Gains w}

theorem Audit.amount (h : Audit V ρ z P g) (ht : Ready T ρ q V) (s : Bool) (a : Axis) :
    g.amount n s a ≤ rise T ρ z P s a := by
  apply add_le_add (add_le_add _ _)
  · exact sum_le_sum fun b _ => ht.rim _ _ _ _ (P s b a).valid (h.outer s a b)
  · exact sum_le_sum fun i _ => ht.spin _ _ _ _ _ _ (h.across s a i)
  · exact sum_le_sum fun i _ => ht.spin _ _ _ _ _ _ (h.along s a i)

theorem Audit.total (h : Audit V ρ z P g) (ht : Ready T ρ q V) (a : Axis) :
    g.total n a ≤ ascent T ρ z P a :=
  add_le_add (h.amount ht false a) (h.amount ht true a)

theorem Audit.pressure {t K u v : ℝ} {p : Bool → d → ℝ}
    (h : Audit V (fun s => diagonal (p s)) z P g) (hv : Good V p)
    (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ha : 16*w*u ≤ g.total n 1 + g.total n 2)
    (hb : 16*w*v ≤ g.total n 0) :
    4*t*u + 2*K*v ≤ XY.Square.pressure t K (2*K) - K/2 := by
  obtain ⟨T,hr⟩ := hv.realize
  have hh := h.total hr
  have hx := mul_le_mul_of_nonneg_left
    (ha.trans (add_le_add (hh 1) (hh 2))) (by positivity : 0 ≤ 2*t)
  have hy := mul_le_mul_of_nonneg_left (hb.trans (hh 0)) hk
  have hu := variational ht hk hr.toMarch z (family_tested P)
  have he := cost_formula (T := T) (ρ := fun s => diagonal (p s)) z P (coef t K)
  simp [Axis,Fin.sum_univ_succ,coef] at he
  have hw : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  apply le_of_mul_le_mul_left _ hw
  linarith only [hx,hy,hu,he]

end SquareBand.Film
