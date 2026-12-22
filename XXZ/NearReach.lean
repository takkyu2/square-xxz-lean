module

public import XXZ.NearTerm

/-!
# Local distances survive periodic identification on each fixed ball
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset

variable {L n : ℕ} {i j y : Site L}

def Far (y : Site L) (n : ℕ) (i : Site L) := ∀ z : Cell, i + project L z = y → n ≤ ‖z‖

theorem Far.ne (h : Far y (n+1) i) : i ≠ y := by
  intro he
  have hh := h 0 (by rw [project_zero,add_zero,he])
  simp at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Far.shrink (h : Far y (n+1) i) : Far y n i := by
  intro z hz
  have hh := h z hz
  push_cast at hh
  linarith

theorem Far.shift (h : Far y (n+1) i) (b : Bool) :
    Far y n (i+project L (step b)) ∧ Far y n (i-project L (step b)) := by
  have hn : ‖step b‖ = 1 := by cases b <;> simp [step,Prod.norm_def]
  constructor
  · intro z hz
    have hh := h (step b + z) (by rw [project_add,← add_assoc]; exact hz)
    push_cast at hh
    linarith [norm_add_le (step b) z]
  intro z hz
  have hp : project L (-step b) = -project L (step b) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← project_add,neg_add_cancel,project_zero]
  have hh := h (-step b + z) (by rw [project_add,← add_assoc,hp,← sub_eq_add_neg]; exact hz)
  push_cast at hh
  linarith [norm_add_le (-step b) z,norm_neg (step b)]

theorem far_limit (x : Cell) (hx : n ≤ ‖x‖) :
    ∀ᶠ L in atTop, Far (project L x) n 0 := by
  let S := Metric.closedBall (0:Cell) (n:ℝ)
  have hs : S.Finite := (isCompact_closedBall ..).finite ⟨inferInstance⟩
  have he : ∀ᶠ L in atTop, ∀ z ∈ S, project L z = project L x → z=x :=
    (hs.eventually_all).mpr fun z _ => project_eventually_eq z x
  filter_upwards [he] with L hl
  intro z hz
  rw [zero_add] at hz
  by_contra! h
  have hz' : z ∈ S := by simpa [S] using h.le
  exact h.not_ge (by rwa [hl z hz' hz])

abbrev Edge (L : ℕ) := Site L × Bool

def dst (a : Edge L) := a.1 + project L (step a.2)

def fromNode (i : Site L) (d : Bool × Bool) : Edge L :=
  (if d.1 then i else i-project L (step d.2),d.2)

def touching (i j : Site L) :=
  (univ.image (fromNode i)) ∪ (univ.image (fromNode j))

theorem count (i j : Site L) : (touching i j).card ≤ 8 := by
  unfold touching
  apply le_trans (card_union_le _ _)
  exact (Nat.add_le_add card_image_le card_image_le).trans (by simp)

theorem inside (h : Far y (n+1) i) (a : Edge L) (ha : a ∈ univ.image (fromNode i)) :
    Far y n a.1 ∧ Far y n (dst a) := by
  obtain ⟨⟨d,b⟩,_,rfl⟩ := mem_image.mp ha
  cases d
  · simpa [fromNode,dst] using And.intro (h.shift b).2 h.shrink
  simpa [fromNode,dst] using And.intro h.shrink (h.shift b).1

theorem outside (a : Edge L) (ha : a ∉ univ.image (fromNode i)) :
    i ≠ a.1 ∧ i ≠ dst a := by
  constructor
  · rintro rfl
    exact ha (mem_image.mpr ⟨(true,a.2),mem_univ _,rfl⟩)
  rintro rfl
  exact ha (mem_image.mpr ⟨(false,a.2),mem_univ _,by simp [fromNode,dst]⟩)

end XY.Square.Near
