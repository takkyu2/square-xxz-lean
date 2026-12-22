module

public import XXZ.Moves

/-!
# Cancellation of translated weights on legal hops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset Diag

def horiz (d : Bool) : ℕ := if d then 1106820 else 1634688
def vert (d : Bool) : ℕ := if d then 51084 else 1106820
def priceTag (d : Bool) := tag (horiz d) (vert d) (if d then g6 else g1)
def excess (d : Bool) (x : ℕ) := (priceTag d x : ℝ) - 17592186044416

abbrev marked (d : Bool) (i j : ℕ) := steps (horiz d) (vert d) i j
def common (d : Bool) : Finset Edge := edges.filter fun e => marked d e.1 e.2

theorem marked_geometry {d : Bool} {i j : ℕ} (h : marked d i j) :
    i ∈ window d ∧ j ∈ window d ∧ active i j ∧ active (i + stride d) (j + stride d) := by
  rw [in_window,in_window]
  have hl : i < 30 := by
    rcases h with ⟨h,_⟩|⟨h,_⟩ <;> exact small (by cases d <;> decide) h
  have aux : ∀ d : Bool, ∀ k : I, ∀ s : Bool, marked d k (k.val+stride s) →
      (widthMask d).testBit k ∧ (widthMask d).testBit (k.val+stride s) ∧
      active k (k.val+stride s) ∧ active (k.val+stride d) (k.val+stride s+stride d) := by
    decide +kernel
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact aux d ⟨i,hl⟩ false (.inl ⟨h,rfl⟩)
  · exact aux d ⟨i,hl⟩ true (.inr ⟨h,rfl⟩)

theorem active_slide {d b : Bool} {e : Edge} (h : marked d e.1 e.2) :
    slide d b e ∈ edges := by
  rw [edges_iff]
  obtain ⟨_,_,h1,h2⟩ := marked_geometry h
  cases b
  · exact h1
  · exact h2

theorem tag_support {x : ℕ} {d : Bool} (h : excess d x ≠ 0) :
    ∃ e ∈ common d, x.testBit e.1 ∧ x.testBit e.2 := by
  let y := x &&& ((horiz d &&& (x >>> 1)) ||| (vert d &&& (x >>> 6)))
  have hy : y ≠ 0 := by
    intro hz
    apply h
    change ((bif Nat.beq y 0 then 17592186044416 else (if d then g6 else g1) x : ℕ) : ℝ) -
      17592186044416 = 0
    rw [show Nat.beq y 0 = true from Nat.beq_eq.mpr hz,Bool.cond_true]
    norm_num
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hy
  simp only [y,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Bool.and_eq_true,
    Bool.or_eq_true] at hi
  obtain ⟨hx,⟨ha,hb⟩|⟨ha,hb⟩⟩ := hi
  · have hm : marked d i (i+1) := .inl ⟨ha,rfl⟩
    refine ⟨(i,i+1),mem_filter.mpr ⟨edges_iff.mpr (marked_geometry hm).2.2.1,hm⟩,hx,?_⟩
    simpa only [add_comm] using hb
  · have hm : marked d i (i+6) := .inr ⟨ha,rfl⟩
    refine ⟨(i,i+6),mem_filter.mpr ⟨edges_iff.mpr (marked_geometry hm).2.2.1,hm⟩,hx,?_⟩
    simpa only [add_comm] using hb

theorem Mobile.tag_zero {σ : Config I} {e : Edge} (h : Mobile σ e) (d b : Bool)
    (he : e ∉ (common d).image (slide d b)) :
    excess d (crop d b (mark (code σ) e)) = 0 := by
  by_contra ht
  obtain ⟨a,ha,hl,hr⟩ := tag_support ht
  rw [crop_bit,Bool.and_eq_true] at hl hr
  exact he (mem_image.mpr ⟨a,ha,h.unique
    (is_near (edges_iff.mp (active_slide (mem_filter.mp ha).2))) hl.1 hr.1⟩)

def markedValue (m : Table I) (d b : Bool) (e : Edge) : ℝ :=
  picked m e fun σ => excess d (crop d b (mark (code σ) e))

variable {ω : State}

theorem mobile_of (h : HardSquare ω) {r : Bool} {e : Edge} (he : e ∈ edges)
    {σ : Config I} (hd : σ (atI e.1) ≠ σ (atI e.2)) (hp : 0 < Diag.prob (view ω r) σ)
    (hq : 0 < Diag.prob (view ω r) (transport e σ)) : Mobile σ e :=
  ⟨edges_iff.mp he,hd,admissible h r σ hp,admissible h r _ hq⟩

theorem total_tags (h : HardSquare ω) (r d b : Bool) :
    ∑ e ∈ edges, markedValue (view ω r) d b e =
      ∑ e ∈ common d, markedValue (view ω r) d b (slide d b e) := by
  have hs : Set.InjOn (slide d b) (common d) := by
    intro a _ c _ hac
    simp only [slide,Prod.mk.injEq,add_left_inj] at hac
    exact Prod.ext hac.1 hac.2
  rw [← sum_image hs]
  symm
  apply sum_subset
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact active_slide (mem_filter.mp ha).2
  intro e he hn
  unfold markedValue picked
  refine (weighted_congr (view_rep h.1 r) (G := fun _ => 0) (fun σ hd hp hq =>
    (mobile_of h he hd hp hq).tag_zero d b hn)).trans ?_
  simp [weighted]

theorem tag_balance (h : HardSquare ω) (r d : Bool) :
    ∑ e ∈ edges, markedValue (view ω r) d false e =
    ∑ e ∈ edges, markedValue (view ω r) d true e := by
  rw [total_tags h,total_tags h]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hl,hr,ha,_⟩ := marked_geometry (mem_filter.mp he).2
  exact mark_balance h.1 r d (excess d) hl hr (near_props (is_near ha)).2.2.1.ne

def charge (k : ℕ) := (pos k : ℝ) - (neg k : ℝ)

theorem charge_eq (x : ℕ) :
    charge x = 800000000000 + (excess false (crop false false x) + excess true (crop true false x)) -
      (excess false (crop false true x) + excess true (crop true true x)) := by
  change ((800000000000 + (priceTag false (crop false false x) +
    priceTag true (crop true false x)) : ℕ) : ℝ) -
    ((priceTag false (crop false true x) + priceTag true (crop true true x) : ℕ) : ℝ) = _
  unfold excess
  push_cast
  ring

def value (m : Table I) (e : Edge) := picked m e fun σ => charge (mark (code σ) e)
def hopping (m : Table I) (e : Edge) := 2 * pair m (atI e.1) (atI e.2)

theorem value_sum (h : HardSquare ω) (r : Bool) :
    ∑ e ∈ edges, value (view ω r) e =
    800000000000 * ∑ e ∈ edges, hopping (view ω r) e := by
  let m := view ω r
  have hh (e : Edge) (he : e ∈ edges) :
      value m e = 800000000000 * hopping m e +
      (markedValue m false false e + markedValue m true false e) -
      (markedValue m false true e + markedValue m true true e) := by
    simp only [value,picked,charge_eq,weighted_sub,weighted_add,
      weighted_const (show Rep m from view_rep h.1 r) (distinct (is_near (edges_iff.mp he)))]
    rfl
  rw [sum_congr rfl hh]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,m,tag_balance h r]
  ring

end XY.Square.Price
