module

public import XXZ.ColorRow

/-!
# Certifying the geometry and entries of a collection of trial operators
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

def legal (p : Style) (x : Atom) :=
  decide (x.keys.map Prod.fst).Nodup && (Dots.charge (x.keys.map Prod.snd) == p.charged) &&
    (if p.flavor = .mirror then x.keys.all (fun t => decide (0 ≤ t.1.1)) else true) &&
    (bif p.charged then true else signY x * signY (quarter x) == 1)

theorem legal_ok (h : legal p x) : fits p x := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,cond_eq_ite] at h
  refine ⟨h.1.1.1,h.1.1.2,fun he => ?_,fun he => ?_⟩
  · have hz := h.1.2
    simpa only [ite_eq_left he,List.all_eq_true,decide_eq_true_eq] using hz
  simpa only [he,Bool.false_eq_true,ite_false,beq_iff_eq] using h.2

def checks (b : Sector) (j : ℕ) (s : Plan) (u : Row) :=
  legal b.style u.atom && u.checks b j s

def Basic (b : Sector) (j : ℕ) (l : List Row) :=
  ∀ u ∈ l, u.OK b j

theorem all_basic {s : Plan} {l : List Row} (hs : Prism.valid s)
    (h : l.all (checks b j s)) : Basic b j l := by
  intro u hu
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h u hu)
  exact validated hs (legal_ok hh.1) hh.2

theorem Basic.append {x y} (h : Basic b j x) (g : Basic b j y) : Basic b j (x++y) :=
  fun u hu => (List.mem_append.mp hu).elim (h u) (g u)

def left (j : ℕ) (u : Row) := encode j u.atom
def right (b : Sector) (u v : Row) := v.right (tag b u.atom)
def testForm (b : Sector) (w) (u v : Row) := (times b:ℝ) * reduced b w u.atom v.atom

theorem entry {u v : Row} (ha : u.OK b j) (hb : v.OK b j) :
    ∀ᶠ w in large, Prism.cross w (ratio w) [left j u] (right b u v) =
      testForm b w u v := by
  filter_upwards [encodes ha.2.1,hb.2.2 u.atom] with w hw he
  rw [Prism.cross,left,hw]
  exact he

end XY.Square.Dots.SpinForm
