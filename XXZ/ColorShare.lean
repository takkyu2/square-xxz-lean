module

public import XXZ.ColorFile

/-!
# Reassembling the positive quadratic forms from their checked pieces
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

open Cohort

variable {D E : Index} {a a' : Report} {p q r : List Row} {u v : Row} {i j m n : ℕ}

variable {x y : ℝ} {f : ℕ → ℝ}

theorem Holds.add {u v : Pages} (h : Holds n i f m u x) (g : Holds n i f m v y) :
    Holds n i f m (Atlas.join u v) (x+y) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := g
  exact ⟨fun k => f k+g k,fun k hk => (hf k hk).add (hg k hk),sum_add_distrib⟩

theorem Holds.mul {u : Pages} (h : Holds n i f m u x) (c : ℤ) :
    Holds n i f m (Atlas.times c u) ((c:ℝ)*x) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨fun k => (c:ℝ)*f k,fun k hk => (hf k hk).mul c,(mul_sum ..).symm⟩

theorem Basic.part (h : Basic b j p) (a m : ℕ) :
    Basic b j (((p.drop a).take m).reverse) := by
  intro u hu
  exact h u (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hu)))

def Block (n i : ℕ) (D : Index) (m : ℕ) (b : Sector) (G : Fund)
    (p q : List Row) (u : Pages) :=
  Credited n i D m u (fun w => form b G w p q)

variable {G : Fund} {U V Z : Pages}

theorem Block.stack (h : Block n i D m b G p r U) (g : Block n i D m b G q r V) :
    Block n i D m b G (p++q) r (Atlas.join U V) := by
  filter_upwards [h,g] with w hw gw
  rw [split_left]
  exact hw.add gw

theorem Block.attach (h : Block n i D m b G p q U) (g : Block n i D m b G p r V) :
    Block n i D m b G p (q++r) (Atlas.join U V) := by
  filter_upwards [h,g] with w hw gw
  rw [split_right]
  exact hw.add gw

theorem join_ok (hp : Basic b j p) (hq : Basic b j q)
    (ha : Block n i D m b G p p U) (hb : Block n i D m b G p q V)
    (hc : Block n i D m b G q q Z) :
    Block n i D m b G (p++q) (p++q) (Atlas.forms U V Z) := by
  filter_upwards [ha,hb,hc] with w hw gw kw
  have he : form b G w (p++q) (p++q) =
      form b G w p p + ((2:ℤ):ℝ)*form b G w p q + form b G w q q := by
    rw [split_left,split_right,split_right,transpose G w hp hq]
    push_cast
    ring
  rw [he]
  exact (hw.add (gw.mul 2)).add kw

def Plus (n i : ℕ) (D : Index) (m : ℕ) (U : Pages) :=
  ∀ᶠ w in large, ∃ u : ℝ, Holds n i (component D w) m U u ∧ 0 ≤ u

theorem block_done (hp : Basic b j p) (ha : Block n i D m b G p p U) :
    Plus n i D m U := by
  filter_upwards [ha,form_pos hp G] with w hw hp' using ⟨_,hw,hp'⟩

theorem Plus.add (h : Plus n i D m U) (g : Plus n i D m V) :
    Plus n i D m (Atlas.join U V) := by
  filter_upwards [h,g] with w hw gw
  obtain ⟨x,hx,hx'⟩ := hw
  obtain ⟨y,hy,hy'⟩ := gw
  exact ⟨_,hx.add hy,add_nonneg hx' hy'⟩

end XY.Square.Dots.SpinForm
