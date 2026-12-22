module

public import XXZ.ColorTriangle

/-!
# Reindexing the same integer identity by moment, degree and test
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

abbrev Pages := Atlas.Pages

def view (q : ℕ → ℝ) (k : ℕ) := fun t => q (512*k+t)

def Holds (n i : ℕ) (q : ℕ → ℝ) (m : ℕ) (u : Pages) (x : ℝ) :=
  ∃ f : ℕ → ℝ, (∀ k < m, Means (Cohort.pick n i (view q k)) (u k) (f k)) ∧
    ∑ k ∈ range m, f k = x

variable {s : Cohort.File}

theorem links (hi : i < n) (q : ℕ → ℝ) (s : Cohort.File) (k j) :
    ∃ x, Means (Cohort.pick n i (q ∘ s.labels)) (Cohort.line n s k j) x ∧
      Means (Cohort.pick n i (view q k)) (loose n s k j) x := by
  induction j with
  | zero => exact ⟨0,means_blank,means_blank⟩
  | succ j ih =>
    obtain ⟨x,ha,hb⟩ := ih
    let t := Nat.add (s.offset k) j
    let e := Nat.land (s.labels t) 511
    refine ⟨_,Means.add (Means.test ?_) ha,(own_packet hi (s.data t) (view q k) e).add hb⟩
    intro h
    have he : s.labels t = 512*k+e := by
      have ht : s.labels t >>> 9 = k := Nat.beq_eq.mp h
      rw [Nat.shiftRight_eq_div_pow] at ht
      change s.labels t = 512*k+(s.labels t &&& (2^9-1))
      rw [Nat.and_two_pow_sub_one_eq_mod,← ht]
      exact (Nat.div_add_mod _ 512).symm
    have hh := own_packet hi (s.data t) (q ∘ s.labels) t
    rw [Function.comp_apply,he] at hh
    exact hh

theorem files (hi : i < n) (q : ℕ → ℝ) (s : Cohort.File) (m) :
    ∃ x, Means (Cohort.pick n i (q ∘ s.labels)) (gatherAll n s m) x ∧
      Holds n i q m (Cohort.pack n s) x := by
  choose f hf hg using fun k => links hi q s k (Cohort.span s k)
  refine ⟨_,?_,f,fun k _ => hg k,rfl⟩
  induction m with
  | zero => rw [sum_range_zero]; exact means_blank
  | succ k ih =>
    rw [sum_range_succ,add_comm (∑ i ∈ range k, _)]
    exact (hf _).add ih

def Credited (n i : ℕ) (D : Index) (m : ℕ) (a : Pages) (f : World → ℝ) :=
  ∀ᶠ w in large, Holds n i (component D w) m a (f w)

theorem Proves.post {f : World → ℝ} (hi : i < n)
    (h : Proves n i D s.labels a f) (he : Cohort.agrees n m s a) :
    Credited n i D m (Cohort.pack n s) f := by
  filter_upwards [h] with w hw
  obtain ⟨x,hx,hg⟩ := files hi (component D w) s m
  have hz := (hw.add (hx.mul (-1))).done he
  rwa [show f w = x by push_cast at hz; linarith]

def screen (n : ℕ) (G : Table) (b : Sector) (j m : ℕ) (h : Hints D) (s : Cohort.File)
    (p q : List Row) :=
  Cohort.agrees n m s (panel n G b j h s.labels q p 0)

def corner (n : ℕ) (G : Table) (b : Sector) (j m : ℕ) (h : Hints D) (s : Cohort.File)
    (p : List Row) :=
  Cohort.agrees n m s (triangle n G b j h s.labels p 0)

theorem screen_ok (hi : i < n) (hp : Basic b j p) (hq : Basic b j q) {G} {h : Hints D}
    (he : screen n G b j m h s p q) :
    Credited n i D m (Cohort.pack n s) (fun w => form b (G i) w p q) :=
  Proves.post hi (panel_ok hi G h s.labels 0 hp hq) he

theorem corner_ok (hi : i < n) (hp : Basic b j p) {G} {h : Hints D}
    (he : corner n G b j m h s p) :
    Credited n i D m (Cohort.pack n s) (fun w => form b (G i) w p p) :=
  Proves.post hi (triangle_ok hi G h s.labels 0 hp) he

end XY.Square.Dots.SpinForm
