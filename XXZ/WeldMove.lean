module

public import XXZ.WeldLocal

/-!
# Local interpolation of the shared row and the adjacent moves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Frame

variable {p : RailSystem α I} {N l : ℕ} (F : Frame p n N l)

variable {C J : Type} (b : α → ℕ → ℤ) {k : ℕ} {s t : Rail α n}
  {u : Tape (Bar (n+1))} {U : Tape (Bar (N+1))}

theorem replace_row (hu : Translates l u U) (he : showRow b t k = showRow b s k + u k) (x) :
    showRow b (F.cut (x,t)) k = showRow b (F.cut (x,s)) k + U k := by
  funext j
  rw [Pi.add_apply]
  induction j using Fin.lastCases with
  | last => simp [show_blank,(hu k).2.2]
  | cast j =>
    rw [show_at,show_at]
    by_cases ho : j.val < l ∨ l+n < j.val
    · rw [(hu k).2.1 j ho,F.fixed x t s j ho,add_zero]
    let i : Fin (n+1) := ⟨j.val-l,by omega⟩
    have hi : j.val = l+i.val := by dsimp [i]; omega
    rw [F.read x t i j hi,F.read x s i j hi,(hu k).1 i j hi]
    simpa only [Pi.add_apply,show_at] using congrFun he i.castSucc

theorem same (he : showRow b t k = showRow b s k) (x) :
    showRow b (F.cut (x,t)) k = showRow b (F.cut (x,s)) k := by
  simpa using F.replace_row b (u := 0) (U := 0) (by intro i; simp [Lies]) (by simpa using he :
    showRow b t k = showRow b s k + (0 : Tape (Bar (n+1))) k) x

def windowRow (s : Rail α n) (k : ℕ) (y : F.Ext × C) := showRow b (F.cut (y.1,s)) k

theorem contains (hb : ∀ x i, b x i = 0 ∨ b x i = 1) (x : F.Ext × C) :
    F.windowRow b s k x ∈ Cylinder N l (rowAt b k s) := by
  refine mem_filter.mpr ⟨?_,F.reads b k x.1 s⟩
  let y := F.windowRow b s k x
  refine mem_image.mpr ⟨fun j => decide (y j = 1),mem_univ _,?_⟩
  funext j
  have he : y j = 0 ∨ y j = 1 := by
    unfold y windowRow showRow
    split
    · exact hb _ _
    exact Or.inl rfl
  change (if decide (y j = 1) then (1:ℤ) else 0) = y j
  rcases he with e|e <;> simp [e]

structure Local (b : α → ℕ → ℤ) (a : C × J → Rail α n) (s : Rail α n)
    (v : J → Bool) (k : ℕ) (u : Tape (Bar (n+1))) (q : Moves J) : Prop where
  source : ∀ e ∈ q.edges, v e.1 = true
  shape : ∀ c i, showRow b (a (c,i)) k =
    if v i then showRow b s k else showRow b s k + u k
  changeAt : ∀ c, ∀ e ∈ q.edges, showRow b (a (c,e.2)) = showRow b (a (c,e.1)) + u

theorem make_gate {a : C × J → Rail α n} {v : J → Bool} {q : Moves J}
    (g : Local b a s v k u q) (hu : Translates l u U) :
    (p.record (showRow b)).Gate (F.insert a) (F.windowRow b s k) v k U q := by
  refine ⟨g.source,?_,?_⟩
  · rintro ⟨x,c⟩ i
    have ht := g.shape c i
    change showRow b (F.cut (x,a (c,i))) k =
      if v i then showRow b (F.cut (x,s)) k else showRow b (F.cut (x,s)) k + U k
    split at ht
    next hi => rw [ite_eq_left hi]; exact F.same b ht x
    next hi => rw [ite_eq_right hi]; exact F.replace_row b hu ht x
  rintro ⟨x,c⟩ e he
  exact F.replace_at b hu (g.changeAt c e he) x

end Frame

end XY.Square.Weld
