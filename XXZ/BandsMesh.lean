module

public import XXZ.BandsFold

/-!
# The folded grid has half weights at zero and at pi
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}

def node (c : Bool) (i : ℕ) := if c then i+1 else i

def point (n : ℕ) (c : Bool) (i : ℕ) := (node c i : ℝ) / n

theorem point_mem (c : Bool) {k : ℕ} (hk : k < n) :
    point n c k ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨by unfold point; positivity,(div_le_one hn).mpr
    (by exact_mod_cast (show node c k ≤ n by unfold node; split <;> omega))⟩

def unit (L : ℕ) (c : Bool) (k : ℕ) : Coord L :=
  ((if c then L+2-k else k : ℕ) : Coord L)

theorem val_unit (h : L+3 = 2*n) (c : Bool) {k : ℕ} (hk : k < n) :
    (unit L c k).val = if c then L+2-k else k := by
  rw [unit,ZMod.val_natCast,Nat.mod_eq_of_lt]
  split <;> omega

theorem fraction_unit (h : L+3 = 2*n) (c : Bool) {k : ℕ} (hk : k < n) :
    fold (rawCoord (unit L c k)) = point n c k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (L:ℝ)+3 = 2*n := by exact_mod_cast h
  have hv := (point_mem c hk).2
  rw [rawCoord,val_unit h c hk,hd]
  cases c
  · simp only [point,node,Bool.false_eq_true,ite_false] at hv ⊢
    have he : 2*(k:ℝ)/(2*n) = k/n := by field_simp
    rw [he,fold,min_eq_left (by linarith)]
  simp only [point,node,ite_true] at hv ⊢
  have he : 2*((L+2-k:ℕ):ℝ)/(2*n) = 2 - ((k+1:ℕ):ℝ)/n := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    linarith
  rw [he,fold,min_eq_right (by linarith),sub_sub_cancel]

def order (h : L+3 = 2*n) : (Bool × Fin n) ≃ Coord L :=
  Equiv.ofBijective (fun z => unit L z.1 z.2) (by
    constructor
    · rintro ⟨c,i⟩ ⟨d,j⟩ he
      have hv := congrArg ZMod.val he
      change (unit L c i).val = (unit L d j).val at hv
      rw [val_unit h c i.isLt,val_unit h d j.isLt] at hv
      cases c <;> cases d <;> simp at hv ⊢ <;> omega
    · intro x
      have hx := x.val_lt
      by_cases he : x.val < n
      · refine ⟨(false,⟨x.val,he⟩),?_⟩
        exact ZMod.natCast_zmod_val x
      refine ⟨(true,⟨L+2-x.val,by omega⟩),?_⟩
      apply ZMod.val_injective
      change (unit L true (L+2-x.val)).val = x.val
      rw [val_unit h true (by omega),ite_eq_left rfl]
      omega)

def panel (n : ℕ) (F : ℝ → ℝ → ℝ) :=
  ∑ c : Bool, ∑ d : Bool, ∑ i ∈ range n, ∑ j ∈ range n, F (point n c i) (point n d j)

theorem panel_eq (h : L+3 = 2*n) (F : ℝ → ℝ → ℝ) :
    ∑ p : Site L, F (fold (rawCoord p.1)) (fold (rawCoord p.2)) = panel n F := by
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (order h)]
  simp only [Fintype.sum_prod_type]
  unfold panel
  apply sum_congr rfl
  intro c _
  simp only [← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (order h)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro j _
  exact congrArg₂ F (fraction_unit h c i.isLt) (fraction_unit h d j.isLt)

end XY.Square.Bands
