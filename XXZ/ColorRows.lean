module

public import XXZ.ColorMono
public import XXZ.PrismLinear

/-!
# Converting spin matchings and longitudinal insertions to the same words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D : Index} {a : Product} {r : ℤ} {p : ℕ → Cell}

def here (x : Cell) := Nat.add (x.1+10).toNat (Nat.mul 32 (x.2+10).toNat)

def Page.test (z : Page) (b : Bool) : Page := ⟨b && z.ok,z.items⟩
def Page.times (z : Page) (k : ℤ) : Page := ⟨z.ok,prod k z.items⟩

theorem Valid.times {z : Page} {g} (h : Valid D z g) (k) :
    Valid D (z.times k) (fun w d => (k:ℝ) * g w d) := by
  intro he
  filter_upwards [h he] with w hw d
  rw [Page.times,prod_sum,hw]

def readPair (τ : Tickets D) (f : Index) (i : ℕ) (k : ℕ) : Page :=
  let b := unpack k
  let a := carry here b
  (sumColor τ f (pairsPoly a) i).test (carry home a == b)

theorem readPair_ok (τ : Tickets D) (f i k) :
    Valid D (readPair τ f i k) (fun w _ => moment w (unpack k)) := by
  intro he
  simp only [readPair,Page.test,Bool.and_eq_true,beq_iff_eq] at he
  filter_upwards [sumColor_ok τ f _ i he.2] with w hw d
  rw [readPair,Page.test,hw,pairs_eval,he.1,moment]

def leftWord (t : Trace) (q : Product) : Product := (q.1,t++q.2)

theorem leftWord_eq (w t l) :
    evaluate w home (l.map (leftWord t)) = run w (place home t) * evaluate w home l := by
  induction l with
  | nil => simp [evaluate]
  | cons a l ih =>
    simp only [evaluate,List.map_cons,total_cons,Matrix.mul_add] at ih ⊢
    rw [ih,unitOp,unitOp,leftWord,place,List.map_append,run_append,Matrix.mul_smul]
    rfl

def headZZ (e : Edge) : Trace := [(here e.1,.z),(here (e.1+step e.2),.z)]
def legZZ (e : Edge) := place home (headZZ e) == [(e.1,.z),(e.1+step e.2,.z)]

def strokeZZ (B : Tile) (e : Edge) :=
  (lines (push here B) .z).map (leftWord (headZZ e))

def readZZ (τ : Tickets D) (f : Index) (i : ℕ) (B : Tile) (e : Edge) :=
  (sumColor τ f (strokeZZ B e) i).test ((push home (push here B) == B) && legZZ e)

theorem readZZ_ok (τ : Tickets D) (f i B e) :
    Valid D (readZZ τ f i B e) (fun w _ => zTest w B e) := by
  intro he
  simp only [readZZ,Page.test,Bool.and_eq_true,beq_iff_eq,legZZ] at he
  filter_upwards [sumColor_ok τ f _ i he.2] with w hw d
  rw [readZZ,Page.test,hw,strokeZZ,leftWord_eq,lines_part,he.1.1,he.1.2,zTest,zz_run]

end XY.Square.Dots.Prism
