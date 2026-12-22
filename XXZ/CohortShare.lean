module

public import XXZ.CohortFile

/-!
# Adding all dual Gram contributions before separating the tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

def loose (n : ℕ) (s : File) (k : ℕ) : ℕ → Report
  | 0 => blank
  | j+1 =>
    let t := Nat.add (s.offset k) j
    sumR (stamp n (Nat.land (s.labels t) 511) (packet n (s.data t))) (loose n s k j)

def pack (n : ℕ) (s : File) : Pages := fun k => loose n s k (span s k)

theorem loose_ok (hi : i < n) (D : Index) (s : File) (w k j) :
    Means (pick n i (value (page D k) w))
      (loose n s k j) (subtotal D (s.atLane i) w k j) := by
  induction j with
  | zero => exact means_blank
  | succ j ih =>
    apply Means.add _ ih
    exact own_packet hi _ _ _

def Tallied (n i : ℕ) (D : Index) (m : ℕ) (a : Pages) (w : World) (x : ℝ) :=
  ∃ f : ℕ → ℝ, (∀ k < m, Means (pick n i (value (page D k) w)) (a k) (f k)) ∧
    ∑ k ∈ range m, f k = x

variable {p q r : Region} {F : Group}

theorem Tallied.add {u v : Pages} (h : Tallied n i D m u w x) (g : Tallied n i D m v w y) :
    Tallied n i D m (join u v) w (x+y) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := g
  exact ⟨fun k => f k+g k,fun k hk => (hf k hk).add (hg k hk),sum_add_distrib⟩

theorem Tallied.mul {u : Pages} (h : Tallied n i D m u w x) (c : ℤ) :
    Tallied n i D m (Atlas.times c u) w ((c:ℝ)*x) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨fun k => (c:ℝ)*f k,fun k hk => (hf k hk).mul c,(mul_sum ..).symm⟩

def Shares (n i : ℕ) (D : Index) (m : ℕ) (F : Family) (p q : Region) (b : Pages) :=
  ∀ᶠ w in large, Tallied n i D m b w (blockForm F w p q)

theorem relocate {s : File} {v} (hi : i < n)
    (h : Carries n i (D ∘ s.labels) a v) (he : agrees n m s a) :
    ∀ᶠ w in large, Tallied n i D m (pack n s) w (v w) := by
  filter_upwards [h] with w hw
  have hz := (hw.add ((gather_ok hi D s w m).mul (-1))).done he
  exact ⟨fun k => subtotal D (s.atLane i) w k (span s k),
    fun k _ => loose_ok hi D s w k (span s k),by push_cast at hz; linarith⟩

theorem share_panel {B s l} (hi : i < n) (hq : Atlas.Good (F i) q)
    (h : testCross n D m B F p q d s l) :
    Shares n i D m (F i) p q (pack n l) :=
  relocate hi (panel_ok B (D ∘ l.labels) s d p 0 hi hq) h

theorem share_corner {B s l} (hi : i < n) (hf : Certified (F i)) (hp : Atlas.Good (F i) p)
    (h : testCorner n D m B F p d s l) : Shares n i D m (F i) p p (pack n l) :=
  relocate hi (triangle_ok B (D ∘ l.labels) s d 0 hi hf hp) h

variable {G : Family} {u v z : Pages}

theorem Shares.stack (h : Shares n i D m G p r u) (g : Shares n i D m G q r v) :
    Shares n i D m G (p++q) r (join u v) := by
  filter_upwards [h,g] with w hw gw
  rw [left_join]
  exact hw.add gw

theorem Shares.attach (h : Shares n i D m G p q u) (g : Shares n i D m G p r v) :
    Shares n i D m G p (q++r) (join u v) := by
  filter_upwards [h,g] with w hw gw
  rw [right_join]
  exact hw.add gw

theorem share_join (hf : Certified G) (hp : Atlas.Good G p) (hq : Atlas.Good G q)
    (ha : Shares n i D m G p p u) (hb : Shares n i D m G p q v) (hc : Shares n i D m G q q z) :
    Shares n i D m G (p++q) (p++q) (forms u v z) := by
  filter_upwards [ha,hb,hc] with w a' b' c'
  have he : blockForm G w (p++q) (p++q) =
      blockForm G w p p + ((2:ℤ):ℝ)*blockForm G w p q + blockForm G w q q := by
    rw [left_join,right_join,right_join,Atlas.transpose hf hp hq]
    push_cast
    ring
  rw [he]
  exact (a'.add (b'.mul 2)).add c'

def Profit (n i : ℕ) (D : Index) (m : ℕ) (a : Pages) :=
  ∀ᶠ w in large, ∃ u : ℝ, Tallied n i D m a w u ∧ 0 ≤ u

theorem share_done (hf : Certified G) (hp : Atlas.Good G p)
    (ha : Shares n i D m G p p u) : Profit n i D m u := by
  filter_upwards [ha,blocks_pos hf hp] with w hw hp' using ⟨_,hw,hp'⟩

theorem Profit.add (h : Profit n i D m u) (g : Profit n i D m v) : Profit n i D m (join u v) := by
  filter_upwards [h,g] with w hw gw
  obtain ⟨x,hx,hx'⟩ := hw
  obtain ⟨y,hy,hy'⟩ := gw
  exact ⟨_,hx.add hy,add_nonneg hx' hy'⟩

end XY.Square.Dots.Cohort
