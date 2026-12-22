module

public import XXZ.ColorAction

/-!
# Checking a single reduced column against the local commutator expansion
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

def times (b : Sector) : ℤ := if b.style.flavor = .gap then 2 else 1

def traceSum (b : Sector) (j : ℕ) (r : Bool) (x : Atom) :=
  Spins.clean (raw b j r (images b x))

def produce (b : Sector) (s : Plan) (u : Terms) :=
  if b.style.flavor = .gap then Spins.clean (advance s u) else u

def approved (b : Sector) (s : Plan) (u : Terms) :=
  if b.style.flavor = .gap then Prism.fits s u else true

theorem produced {s : Plan} (hs : Prism.valid s) (h : approved b s l) :
    ∀ᶠ w in large, rowOp w home (ratio w) (produce b s l) =
      (times b:ℂ) • operate b w (rowOp w home (ratio w) l) := by
  by_cases he : b.style.flavor = .gap
  · simp only [approved,he,ite_true] at h
    filter_upwards [Prism.travel hs h (6,6)] with w hw
    simp only [produce,he,ite_true,Prism.clean,times,Int.cast_ofNat,operate]
    exact (hw (ratio w)).symm
  exact Eventually.of_forall fun w => by simp [produce,times,operate,he]

structure Row where
  index : ℕ
  key : ℕ
  plain : Terms
  odd : Terms

def Row.atom (u : Row) : Atom := ⟨1,place home (Prism.label u.key)⟩
def Row.right (u : Row) (r : Bool) := bif r then u.odd else u.plain

def Row.check (b : Sector) (j : ℕ) (s : Plan) (u : Row) (r : Bool) :=
  let l := traceSum b j r u.atom
  approved b s l && (produce b s l == u.right r)

def Row.checks (b : Sector) (j : ℕ) (s : Plan) (u : Row) :=
  encodable j u.atom && (images b u.atom).all (fun y => encodable j (adjust b y.1)) &&
    u.check b j s false &&
    (if b.style.flavor = .mirror then u.check b j s true else true)

def Row.OK (b : Sector) (j : ℕ) (u : Row) :=
  fits b.style u.atom ∧ encodable j u.atom ∧
    ∀ x, ∀ᶠ w in large,
      pairVal w (normalized w j x)
        (rowOp w home (ratio w) (u.right (tag b x))) =
      (times b:ℝ) * reduced b w x u.atom

theorem validated {s : Plan} (hs : Prism.valid s) {u : Row} (hv : fits b.style u.atom)
    (h : u.checks b j s) : u.OK b j := by
  simp only [Row.checks,Bool.and_eq_true] at h
  refine ⟨hv,h.1.1.1,fun x => ?_⟩
  have hc : u.check b j s (tag b x) := by
    unfold tag
    split
    · rename_i hm
      rw [ite_eq_left hm] at h
      cases parity x
      · exact h.1.2
      exact h.2
    exact h.1.2
  simp only [Row.check,Bool.and_eq_true,beq_iff_eq] at hc
  filter_upwards [produced hs hc.1,raw_eq b j _ h.1.1.2 x] with w hw he
  rw [← hc.2,hw,pair_z,traceSum,Prism.clean,he,projected_expansion]

end XY.Square.Dots.SpinForm
