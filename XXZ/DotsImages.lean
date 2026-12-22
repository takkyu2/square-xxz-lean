module

public import XXZ.DotsEntry

/-!
# One-sided orbit sums and checking the projected column images
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def quartet (s t : ℤ) (B : Tile) : Lin Tile :=
  [(B,1),(push flipX B,s),(push flipY B,t),(push flipX (push flipY B),t*s)]

def orbit : Mode → Tile → Lin Tile
  | .half b, B => [(push wall B,1),(push wall (push flipY B),sign b)]
  | .skew, B => quartet (-1) 1 B
  | .both b c, B => quartet (sign b) (sign b) B ++
    (quartet (sign b) (sign b) (push diag B)).map fun a => (a.1,sign c*a.2)

def parity (r a b : Bool) : ℤ :=
  if r then (if a then (if b then -1 else 0) else (if b then 0 else 1)) else 1

theorem orbit_form (m : Mode) (w A B) :
    form m w A B =
      (parity m.rp (odd A) (odd B):ℝ) * val (full w A) (orbit m B) := by
  cases m
  · simp [form,projectQ,base,parity,Mode.rp,code,odd,push,orbit,val]; split_ifs <;> ring
  · simp [form,axes,projectQ,base,Mode.rp,parity,orbit,quartet,val]; ring
  · simp [form,axes,projectQ,base,Mode.rp,parity,orbit,quartet,val]; ring

structure Column where
  key : ℕ
  flag : Bool
  turns : Lin ℕ
  weights : List ℤ

def validTile (A : Tile) : Bool :=
  sound A.1 A.2.length && decide A.2.Nodup

theorem valid_tile {A} (h : validTile A) : Fit A := by
  simpa only [validTile,Fit,Bool.and_eq_true,decide_eq_true_eq] using h

def Column.info (a : Column) := tile a.key

def Column.audit (m : Mode) (a : Column) : Bool :=
  validTile a.info &&
  (!m.rp || a.info.2.all (fun x => decide (0 ≤ x.1))) &&
  (a.flag == odd a.info) &&
  (a.turns.map (fun x => (tile x.1,x.2)) == orbit m a.info)

structure Ready (m : Mode) (a : Column) : Prop where
  ok : Accept m.rp a.info
  equal : a.flag = odd a.info
  turns : a.turns.map (fun x => (tile x.1,x.2)) = orbit m a.info

variable {m : Mode} {a b : Column}

theorem ready (h : Column.audit m a) : Ready m a := by
  simp only [Column.audit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨⟨valid_tile h.1.1.1,fun h' => h.1.1.2.resolve_left (by simp [h'])⟩,h.1.2,h.2⟩

def each (d : Names) (R : Library) (H : Index) (X : ℕ) : Lin ℕ → ℕ → Report
  | [], _ => blank
  | b::l, i => sumR (mulR b.2 (useRule d R X b.1 (H i))) (each d R H X l (Nat.succ i))

theorem each_ok (d : Names) (R H X l i) :
    Comes d.D (each d R H X l i)
      (fun w => val (full w (tile X)) (l.map fun x => (tile x.1,x.2))) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons b l ih => exact ((use_ok d R X b.1 (H i)).mul b.2).add (ih (i+1))

def projectRow (d : Names) (R : Library) (H : Index) (m : Mode) (a b : Column) (i : ℕ) :=
  let z := parity m.rp a.flag b.flag
  bif z == 0 then blank else mulR z (each d R H a.key b.turns i)

theorem projected (d : Names) (R H i) (ha : Ready m a) (hb : Ready m b) :
    Comes d.D (projectRow d R H m a b i) (fun w => form m w a.info b.info) := by
  filter_upwards [each_ok d R H a.key b.turns i] with w hw
  rw [orbit_form,← hb.turns,← hb.equal,← ha.equal]
  simp only [projectRow,cond_eq_ite,beq_iff_eq]
  split
  · rename_i he
    rw [he,Int.cast_zero,zero_mul]
    exact means_blank
  exact hw.mul _

end XY.Square.Dots
