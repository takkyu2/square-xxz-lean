module

public import XXZ.AtlasPages

/-!
# Tiling the symmetric quadratic form without duplicating any crossing
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}
  {F : Family} {p q : Region} {x y : World → ℝ}

variable {r : Region} {a b c : Pages}

theorem Good.join (hp : Good F p) (hq : Good F q) : Good F (p++q) := by
  intro v hv u hu
  exact (List.mem_append.mp hu).elim (hp v hv u) (hq v hv u)

theorem transpose (hf : Certified F) (hp : Good F p) (hq : Good F q) (w) :
    blockForm F w q p = blockForm F w p q := by
  rw [blockForm,total_comm,blockForm]
  exact total_eq fun i hi => total_eq fun j hj => bond_symm hf hq hp hj hi w

theorem left_join (F w p q r) : blockForm F w (p++q) r =
    blockForm F w p r + blockForm F w q r := total_append ..

theorem right_join (F w p q r) : blockForm F w p (q++r) =
    blockForm F w p q + blockForm F w p r := by simp only [blockForm,total_append,total_add]

def Cross (D : Index) (n : ℕ) (F : Family) (p q : Region) (a : Pages) :=
  Gives D n a (fun w => blockForm F w p q)

def forms (a b c : Pages) := join (join a (times 2 b)) c

theorem Cross.stack (ha : Cross D n F p r a) (hb : Cross D n F q r b) :
    Cross D n F (p++q) r (join a b) := by
  simp only [Cross,left_join]
  exact Gives.add ha hb

theorem Cross.attach (ha : Cross D n F p q a) (hb : Cross D n F p r b) :
    Cross D n F p (q++r) (join a b) := by
  simp only [Cross,right_join]
  exact Gives.add ha hb

theorem square_join (hf : Certified F) (hp : Good F p) (hq : Good F q)
    (ha : Cross D n F p p a) (hb : Cross D n F p q b) (hc : Cross D n F q q c) :
    Cross D n F (p++q) (p++q) (forms a b c) := by
  filter_upwards [((Gives.add ha (Gives.mul hb 2)).add hc)] with w hw
  have he : blockForm F w (p++q) (p++q) =
      blockForm F w p p + ((2:ℤ):ℝ)*blockForm F w p q + blockForm F w q q := by
    rw [left_join,right_join,right_join,transpose hf hp hq]
    push_cast
    ring
  rw [he]
  exact hw

def Earns (D : Index) (n : ℕ) (a : Pages) :=
  ∀ᶠ w in large, w.Iso → ∃ z : ℝ, Amount D n a w z ∧ 0 ≤ z

def Profits (D : Index) (n : ℕ) (a : Pages) :=
  ∀ᶠ w in large, ∃ z : ℝ, Amount D n a w z ∧ 0 ≤ z

theorem square_all (hf : Certified F) (hp : Good F p) (ha : Cross D n F p p a) :
    Profits D n a := by
  filter_upwards [ha,blocks_pos hf hp] with w hw h' using ⟨_,hw,h'⟩

theorem square_done (hf : Certified F) (hp : Good F p) (ha : Cross D n F p p a) :
    Earns D n a := (square_all hf hp ha).mono fun _ h _ => h

theorem Earns.add (ha : Earns D n a) (hb : Earns D n b) : Earns D n (join a b) := by
  filter_upwards [ha,hb] with w hw h' hi
  obtain ⟨u,hu,hu'⟩ := hw hi
  obtain ⟨v,hv,hv'⟩ := h' hi
  exact ⟨_,hu.add hv,add_nonneg hu' hv'⟩

def testCross (D : Index) (n : ℕ) (B : Book) (F : Family) (p q : Region)
    (d : ℕ) (s : Script) (l : Slice) :=
  agrees D n l none (panel B (D ∘ l.labels) s F d q p 0)

def testCorner (D : Index) (n : ℕ) (B : Book) (F : Family) (p : Region)
    (d : ℕ) (s : Script) (l : Slice) :=
  agrees D n l none (triangle B (D ∘ l.labels) s F d p 0)

theorem panel_done {B s l} (hq : Good F q) (h : testCross D n B F p q d s l) :
    Cross D n F p q (spread l) :=
  relocate (E:=none) (panel_ok B (D ∘ l.labels) s d p 0 hq) h

theorem corner_done {B s l} (hf : Certified F) (hp : Good F p)
    (h : testCorner D n B F p d s l) : Cross D n F p p (spread l) :=
  relocate (E:=none) (triangle_ok B (D ∘ l.labels) s d 0 hf hp) h

end XY.Square.Dots.Atlas
