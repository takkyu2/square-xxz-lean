module

public import XXZ.DotsBound
public import XXZ.Sheet.Gram.FastProof

/-!
# Positive spatial blocks with packed rectangular Gram factors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Atlas

open Finset SquareBand.Gram

variable {m : Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Index}

structure Item where
  site : ℕ
  turns : Lin ℕ
  digits : ℕ

def Item.info (u : Item) := tile u.site

def Item.audit (m : Mode) (u : Item) :=
  validTile u.info &&
  (!m.rp || u.info.2.all (fun x => decide (0 ≤ x.1))) &&
  (u.turns.map (fun x => (tile x.1,x.2)) == orbit m u.info)

def Valid (m : Mode) (a : Item) :=
  Accept m.rp a.info ∧ a.turns.map (fun x => (tile x.1,x.2)) = orbit m a.info

theorem checked {a : Item} (h : a.audit m) : Valid m a := by
  simp only [Item.audit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨⟨valid_tile h.1.1,fun h' => h.1.2.resolve_left (by simp [h'])⟩,h.2⟩

def scalar (g : Format) (d : ℕ) (a b : Item) :=
  dot g.width g.lane g.rank (g.fast d a.digits) (g.fast d b.digits)

def factor (g : Format) (d : ℕ) (a : Item) (i : ℕ) :=
  SquareBand.Gram.entry g.width (g.raw d a.digits) i

theorem scalar_eq (h : g.ready d) (a b : Item) :
    (scalar g d a b:ℝ) = ∑ i ∈ range g.rank, (factor g d a i:ℝ) * factor g d b i := by
  rw [scalar,g.dot_eq h]
  simp only [Int.cast_sum,Int.cast_mul,factor]

def weighted (g : Format) (d : ℕ) (m : Mode) (w : World) (a b : Item) :=
  (scalar g d a b:ℝ) * form m w a.info b.info

theorem swap (hg : g.ready d) {a b : Item} (ha : Valid m a) (hb : Valid m b) (w) :
    weighted g d m w a b = weighted g d m w b a := by
  have he : (scalar g d a b:ℝ) = scalar g d b a := by
    rw [scalar_eq hg,scalar_eq hg]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [weighted,weighted,he,(proj_law m).swap w ha.1 hb.1]

abbrev Group := List Item
def Legal (m : Mode) (u : Group) := ∀ a ∈ u, Valid m a

def rect (g : Format) (d : ℕ) (m : Mode) (w : World) (u v : Group) :=
  total u fun a => total v fun b => weighted g d m w a b

theorem total_sum {α : Type} {ι : Type} (s : Finset ι) (l : List α) (f : ι → α → ℝ) :
    (total l fun a => ∑ k ∈ s, f k a) = ∑ k ∈ s, total l (f k) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons,ih,sum_add_distrib]

theorem gram_positive (hg : g.ready d) {l : Group} (hl : Legal m l) :
    ∀ᶠ w in large, 0 ≤ rect g d m w l l := by
  let rows := fun i => l.map fun a => (a.info, factor g d a i)
  have h (i) : ∀ᶠ w in large, 0 ≤ bil (rows i) (rows i) (form m w) := by
    apply (proj_law m).pos
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact (hl a ha).1
  filter_upwards [(eventually_all_finite (range g.rank).finite_toSet).mpr
    (fun i _ => h i)] with w hw
  have hc := sum_nonneg (s:=range g.rank) (f:=fun i => bil (rows i) (rows i) (form m w)) hw
  simp only [bil,rows,total_map,← total_sum] at hc
  simpa only [rect,weighted,scalar_eq hg,sum_mul] using hc

end XY.Square.Dots.Atlas
