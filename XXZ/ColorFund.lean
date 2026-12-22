module

public import XXZ.ColorChecks

/-!
# Directional Gram factors and positivity for a whole symmetry block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.SpinForm

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands Prism
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z : Atom} {p : Style}

open Spins

variable {b : Sector} {j k i : ℕ} {l v : Terms}

open SquareBand.Gram

structure Fund where
  form : SquareBand.Gram.Format
  level : ℕ
  keys : Index
  factor : ℕ
  ready : form.ready level

def Fund.basis (F : Fund) (u : Row) (i : ℕ) :=
  SquareBand.Gram.entry F.form.width (F.form.raw F.level (F.keys u.index)) i

def Fund.pay (F : Fund) (u v : Row) :=
  Int.mul (Int.ofNat F.factor) (dot F.form.width F.form.lane F.form.rank
    (F.form.fast F.level (F.keys u.index)) (F.form.fast F.level (F.keys v.index)))

theorem Fund.pay_eq (F : Fund) (u v) :
    (F.pay u v:ℝ) = F.factor * ∑ i ∈ range F.form.rank, (F.basis u i:ℝ) * F.basis v i := by
  unfold pay
  change (((F.factor:ℤ)*dot _ _ _ _ _:ℤ):ℝ) = _
  rw [Int.cast_mul,F.form.dot_eq F.ready]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Fund.basis]

def weighted (b : Sector) (F : Fund) (w : World) (u v : Row) :=
  (F.pay u v:ℝ) * testForm b w u v

theorem weighted_sym {u v} (a : Row.OK b j u) (c : Row.OK b j v) (F w) :
    weighted b F w u v = weighted b F w v u := by
  have h : (F.pay u v:ℝ) = F.pay v u := by
    rw [Fund.pay_eq,Fund.pay_eq]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [weighted,weighted,h,testForm,testForm,(reduced_rule b).swap w a.1 c.1]

def form (b : Sector) (F : Fund) (w : World) (l r : List Row) :=
  Dots.total l fun u => Dots.total r fun v => weighted b F w u v

theorem form_pos {l} (h : Basic b j l) (F : Fund) :
    ∀ᶠ w in large, 0 ≤ form b F w l l := by
  let group := fun i => l.map fun x => (x.atom,F.basis x i)
  have he (i) : ∀ᶠ w in large, 0 ≤ bil (group i) (group i) (reduced b w) := by
    apply (reduced_rule b).pos
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact (h _ ha).1
  filter_upwards [(eventually_all_finite (range F.form.rank).finite_toSet).mpr
    (fun i _ => he i)] with w hw
  have hc := sum_nonneg (s:=range F.form.rank) (f:=fun i =>
    bil (group i) (group i) (reduced b w)) hw
  have hq : (0:ℝ) ≤ times b := by unfold times; split <;> norm_num
  refine (mul_nonneg (Nat.cast_nonneg (α:=ℝ) F.factor) (mul_nonneg hq hc)).trans_eq ?_
  simp only [bil,group,total_map,← Atlas.total_sum,← total_mul,form,weighted,Fund.pay_eq,testForm]
  exact total_eq fun _ _ => total_eq fun _ _ => by rw [← sum_mul]; ring

end XY.Square.Dots.SpinForm
