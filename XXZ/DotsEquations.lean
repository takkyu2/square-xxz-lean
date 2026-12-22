module

public import XXZ.DotsBlock

/-!
# Exact report comparison and stationary linear combinations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def confirms (a b : Report) := (a.ok == b.ok) && (a.out == b.out) && Nat.beq a.cost b.cost

theorem confirms_eq {a b : Report} (h : confirms a b) : a = b := by
  cases a
  cases b
  simpa [confirms,Nat.beq_eq,and_assoc] using h

theorem Positive.replace {D r s} (h : Positive D r) (hc : confirms r s) : Positive D s :=
  confirms_eq hc ▸ h

structure Contact where
  start : ℕ
  axis : Bool
  hint : ℕ

def Contact.edge (c : Contact) : Edge := (pixel c.start,c.axis)

structure Equation where
  center : ℕ
  scale : ℤ
  terms : List Contact

def focus (B : Tile) (v : List Edge) :=
  validTile B && odd B && decide v.Nodup && covers B.2 v

def edgeKey (c : Contact) :=
  let y := Nat.add c.start (bif c.axis then 32 else 1)
  Nat.mul 8 (Nat.add 2 (Nat.mul 16 (Nat.add c.start (Nat.mul 1024 y))))

def contact (d : Names) (R : Library) (k : ℕ) (c : Contact) :=
  testR (tile (edgeKey c) == fromEdge c.edge) (useRule d R (edgeKey c) k c.hint)

def line (d : Names) (R : Library) (k : ℕ) : List Contact → Report
  | [] => blank
  | c::l => sumR (contact d R k c) (line d R k l)

def equation (d : Names) (R : Library) (e : Equation) :=
  testR (focus (tile e.center) (e.terms.map Contact.edge))
    (mulR e.scale (line d R e.center e.terms))

def equations (d : Names) (R : Library) : List Equation → Report
  | [] => blank
  | e::l => sumR (equation d R e) (equations d R l)

theorem contact_ok (d : Names) (R k c) :
    Comes d.D (contact d R k c) (fun w => full w (fromEdge c.edge) (tile k)) := by
  apply Comes.test
  intro hc
  have he := use_ok d R (edgeKey c) k c.hint
  rw [eq_of_beq hc] at he
  exact he

theorem line_ok (d : Names) (R k l) :
    Comes d.D (line d R k l)
      (fun w => total (l.map Contact.edge) fun e => full w (fromEdge e) (tile k)) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a l ih => exact (contact_ok d R k a).add ih

/-- Contribution of an antisymmetric probe against the isotropic Hamiltonian,
kept as an explicit linear functional away from the isotropic surface. -/
def Equation.value (e : Equation) (w : World) :=
  if focus (tile e.center) (e.terms.map Contact.edge) then
    (e.scale:ℝ) * total (e.terms.map Contact.edge) (fun a => full w (fromEdge a) (tile e.center))
  else 0

theorem Equation.zero (e : Equation) : ∀ᶠ w in large, w.Iso → e.value w = 0 := by
  by_cases h : focus (tile e.center) (e.terms.map Contact.edge) = true
  · have h' := h
    simp only [focus,Bool.and_eq_true,decide_eq_true_eq] at h'
    filter_upwards [station (valid_tile h'.1.1.1) h'.1.1.2 h'.1.2 h'.2] with w hw hi
    rw [Equation.value,ite_eq_left h,hw hi,mul_zero]
  exact Eventually.of_forall fun w _ => ite_eq_right h

theorem eqn_value {D : Index} {e : Equation} {r : Report}
    (h : Comes D r (fun w => total (e.terms.map Contact.edge)
      fun a => full w (fromEdge a) (tile e.center))) :
    Comes D (testR (focus (tile e.center) (e.terms.map Contact.edge))
      (mulR e.scale r)) e.value := by
  apply Comes.test
  intro he
  filter_upwards [h.mul e.scale] with w hw
  rw [Equation.value,ite_eq_left he]
  exact hw

theorem equation_ok (d : Names) (R e) :
    Comes d.D (equation d R e) e.value :=
  eqn_value (line_ok d R e.center e.terms)

theorem equations_ok (d : Names) (R l) : Positive d.D (equations d R l) := by
  induction l with
  | nil => exact fun _ => Eventually.of_forall fun _ _ => ⟨0,means_blank,le_rfl⟩
  | cons e l ih =>
    apply Positive.add _ ih
    intro _
    filter_upwards [equation_ok d R e,e.zero] with w hw hz hi
    rw [hz hi] at hw
    exact ⟨0,hw,le_rfl⟩

end XY.Square.Dots
