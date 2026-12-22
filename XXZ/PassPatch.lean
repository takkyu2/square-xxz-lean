module

public import XXZ.PassShift

/-!
# A lifted horizontal coordinate and a uniform action bound on each local patch
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}

def chart (R : ℕ) (x : Site L) (v : Site L → ℝ) :=
  ∀ w : Cell, count w ≤ R+1 → v (x+project L w) = (w.1:ℝ)

theorem local_chart (x : Site L) (hL : 2*R ≤ L) : ∃ v, chart R x v := by
  let P (y : Site L) (w : Cell) := count w ≤ R+1 ∧ x+project L w = y
  let v (y : Site L) : ℝ := if h : ∃ w, P y w then ((Classical.choose h).1:ℝ) else 0
  refine ⟨v,?_⟩
  intro w hw
  let y := x+project L w
  have hh : ∃ z, P y z := ⟨w,hw,rfl⟩
  unfold v
  rw [dite_eq_left hh]
  congr 1
  obtain ⟨hz,he⟩ := Classical.choose_spec hh
  have hi := congrArg Prod.fst (add_left_cancel he : project L (Classical.choose hh) = project L w)
  have ht : (((Classical.choose hh).1 - w.1 : ℤ) : Coord L) = 0 := by
    rw [Int.cast_sub,sub_eq_zero]
    exact hi
  have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht)
    (by rw [Int.natAbs_natCast]; unfold count at hz hw; omega)
  exact sub_eq_zero.mp heq

theorem chart.zero {v : Site L → ℝ} (hv : chart R x v) : v x = 0 := by
  simpa using hv 0 (by simp [count])

theorem chart.edge {v : Site L → ℝ} (hv : chart R x v) (hi : Close R x i.1) :
    v (tip i) - v i.1 = if i.2 then 0 else 1 := by
  obtain ⟨w,hw,he⟩ := hi
  have hh := hv (w+step i.2) (by
    unfold count at *
    cases i.2 <;> simp [step] <;> omega)
  rw [project_add,← add_assoc,he] at hh
  have hu := hv w (by omega)
  rw [he] at hu
  rw [tip,hh,hu]
  cases i.2 <;> simp [step]

def packet (L R : ℕ) (x : Site L) := SwapTail.around R x ×ˢ (univ : Finset Bool)

def price (R : ℕ) := (2*R+1:ℝ)^2*2

theorem price_one (R : ℕ) : 1 ≤ price R := by
  have : (1:ℝ) ≤ 2*R+1 := by linarith [Nat.cast_nonneg (α:=ℝ) R]
  unfold price
  linarith [one_le_pow₀ this (n:=2)]

theorem chart.action {v : Site L → ℝ} (hv : chart R x v)
    (h : ∀ i, strain ψ g i ≤ a^2) :
    SwapTail.action ψ (packet L R x) (g - moment v) ≤ (price R*a)^2 := by
  apply le_trans (b:=∑ _ ∈ packet L R x, a^2)
  · apply sum_le_sum
    intro i hi
    rw [debit_eq (hv.edge (i:=i) (mem_around.mp (mem_product.mp hi).1))]
    exact h i
  rw [sum_const,nsmul_eq_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (le_self_pow₀ (price_one R) (by decide : (2:ℕ)≠0))
  rw [packet,card_product,card_univ,Fintype.card_bool,price]
  exact_mod_cast Nat.mul_le_mul_right 2 (around_card R x)

theorem local_run {w : Cell} (hw : count w ≤ R) (x : Site L) :
    Run (packet L R x) (2*R) (SwapTail.turn x (x+project L w)) :=
  (short x w (fun u hu k => mem_product.mpr
    ⟨mem_around.mpr ⟨u,hu.trans hw,rfl⟩,mem_univ k⟩)).run.increase (by omega)

end XY.Square.Pass
