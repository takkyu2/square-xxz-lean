module

public import XXZ.Views
public import XXZ.Weighted

/-!
# Diagonal and marked-edge functions on two translated overlaps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Diag Finset

variable {ω : State}

def stride (d : Bool) : ℕ := if d then 6 else 1
def widthMask (d : Bool) : ℕ := if d then 8126430 else 243136462
def disp (d b : Bool) : ℕ := if b then stride d else 0
def crop (d b : Bool) (x : ℕ) : ℕ := (x >>> disp d b) &&& widthMask d
def window (d : Bool) : Finset ℕ := (range 30).filter fun i => (widthMask d).testBit i
abbrev Q (d : Bool) := ↥(window d)

theorem next_iff {d : Bool} {i : ℕ} : (widthMask d).testBit i = true ↔ near i (i + stride d) := by
  cases d <;> simp [widthMask,near,steps,stride]

theorem in_window {d : Bool} {i : ℕ} : i ∈ window d ↔ (widthMask d).testBit i = true := by
  simp only [window,mem_filter,mem_range,and_iff_right_iff_imp]
  exact fun h => smallP (near_props (next_iff.mp h)).1

theorem window_near {d : Bool} {i : ℕ} (h : i ∈ window d) : near i (i+stride d) :=
  next_iff.mp (in_window.mp h)

theorem in_P {d : Bool} {i : ℕ} (h : i ∈ window d) (b : Bool) : P (i + disp d b) := by
  have he := near_props (window_near h)
  cases b
  · exact he.1
  · exact he.2.1

def sub (d b : Bool) : Q d ↪ I where
  toFun i := atI (i.val + disp d b)
  inj' := by
    intro i j he
    apply Subtype.ext
    apply Nat.add_right_cancel (m := disp d b)
    simpa only [atI_val (smallP (in_P i.property b)),atI_val (smallP (in_P j.property b))]
      using congrArg Fin.val he

def localCode (d : Bool) (σ : Config (Q d)) :=
  pack (fun i => if h : i ∈ window d then σ ⟨i,h⟩ else false) 30

theorem crop_bit (d b : Bool) (x i : ℕ) :
    (crop d b x).testBit i = (x.testBit (i+disp d b) && (widthMask d).testBit i) := by
  rw [crop,Nat.testBit_and,Nat.testBit_shiftRight,add_comm]

theorem localCode_eq (d b : Bool) (σ : Config I) :
    localCode d (σ ∘ sub d b) = crop d b (code σ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [localCode,pack_bit,crop_bit]
  by_cases hi : i ∈ window d
  · have hv : i < 30 := smallP (near_props (window_near hi)).1
    rw [bitP σ (in_P hi b),in_window.mp hi,Bool.and_true,decide_eq_true hv,Bool.true_and,dite_eq_left hi]
    rfl
  · simp [hi,Bool.eq_false_iff.mpr (mt in_window.mpr hi)]

theorem translates (h : TI ω) (r d : Bool) :
    pull (sub d false) (view ω r) = pull (sub d true) (view ω r) := by
  let a := if d then !r else r
  have he : (sub d true).trans (place r) =
      ((sub d false).trans (place r)).trans (Equiv.addLeft (step a)).toEmbedding := by
    apply Function.Embedding.ext
    intro i
    change place r (atI (i.val + stride d)) = step a + place r (atI i.val)
    rw [neighbor r (window_near i.property),add_comm]
    cases d <;> simp [stride,a]
  rw [view,pull_comp,pull_comp,he,pull_shift h]

theorem balance (h : TI ω) (r d : Bool) (f : ℕ → ℝ) :
    mean (view ω r) (fun σ => f (crop d false (code σ))) =
    mean (view ω r) (fun σ => f (crop d true (code σ))) := by
  have he := congrArg (fun m : Table (Q d) => mean m (fun τ => f (localCode d τ)))
    (translates h r d)
  simpa only [mean_pull (view_rep h r),localCode_eq] using he

theorem flow_eq (h : TI ω) (r : Bool) :
    mean (view ω r) (fun σ => (outflow (code σ) : ℝ)) =
    mean (view ω r) (fun σ => (inflow (code σ) : ℝ)) := by
  have hf (x : ℕ) : outflow x = f1 (crop false false x) + f6 (crop true false x) := by
    rfl
  have hg (x : ℕ) : inflow x = f1 (crop false true x) + f6 (crop true true x) := rfl
  simp only [hf,hg,Nat.cast_add,mean_add]
  rw [balance h r false (fun n => (f1 n : ℝ)),balance h r true (fun n => (f6 n : ℝ))]

def mark (x : ℕ) (e : Edge) := x ||| 2^e.1 ||| 2^e.2

def slide (d b : Bool) (e : Edge) : Edge := (e.1 + disp d b, e.2 + disp d b)

theorem mark_crop (d b : Bool) (x : ℕ) {e : Edge}
    (hl : e.1 ∈ window d) (hr : e.2 ∈ window d) :
    crop d b (mark x (slide d b e)) = mark (crop d b x) e := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [crop_bit,mark,slide,Nat.testBit_or,Nat.testBit_two_pow,add_left_inj]
  by_cases hi : e.1 = i
  · subst i; simp [in_window.mp hl]
  by_cases hj : e.2 = i
  · subst i; simp [in_window.mp hr]
  simp [hi,hj]

def picked (m : Table I) (e : Edge) (F : Config I → ℝ) :=
  weighted m (atI e.1) (atI e.2) F

theorem mark_balance (h : TI ω) (r d : Bool) (f : ℕ → ℝ) {e : Edge}
    (hl : e.1 ∈ window d) (hr : e.2 ∈ window d) (hne : e.1 ≠ e.2) :
    picked (view ω r) (slide d false e) (fun σ => f (crop d false (mark (code σ) (slide d false e)))) =
    picked (view ω r) (slide d true e) (fun σ => f (crop d true (mark (code σ) (slide d true e)))) := by
  let F (τ : Config (Q d)) := f (mark (localCode d τ) e)
  let i : Q d := ⟨e.1,hl⟩
  let j : Q d := ⟨e.2,hr⟩
  have hn : i ≠ j := fun h => hne (congrArg Subtype.val h)
  have aux (b) : picked (view ω r) (slide d b e)
      (fun σ => f (crop d b (mark (code σ) (slide d b e)))) =
      weighted (pull (sub d b) (view ω r)) i j F := by
    rw [weighted_pull (view_rep h r) (sub d b) hn]
    simp only [F,localCode_eq,mark_crop d b _ hl hr]
    rfl
  rw [aux,aux,translates h]

end XY.Square.Price
