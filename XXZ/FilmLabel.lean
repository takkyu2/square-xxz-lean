module

public import XXZ.FilmTags

/-!
# Signed column slices for closed and exposed transfers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}
variable {w : ℕ}

abbrev Tag (w : ℕ) := Col w → Bool × ℕ

def initial (w : ℕ) : Tag w := fun c => (false,columnCode w c)

def toggle (a : Axis) (i : Fin w) (f : Tag w) : Tag w :=
  fun c => (negative a (c.1 i) ^^ (f (alter a i c)).1,(f (alter a i c)).2)

def hiddenCode (w : ℕ) : Hidden w ≃ Fin (2^w * 2) :=
  ((bits false w).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

structure Labeled (r : ℕ) (ts : Slices) (T : Col w → Mat (Fin r)) (f : Tag w) : Prop where
  checked : checkedSign r ts = true
  size : r ≤ 32
  cap : Capacity T 2
  bound : ∀ c, (f c).2 < ts.length
  value : ∀ c, T c = marked r ts (f c)

variable {T : Col w → Mat (Fin r)} {f : Tag w}

theorem labeled (hr : r ≤ 32) (hc : checkedSign r ts = true)
    (hl : ts.length = 2^w*4) (h : Capacity (tensor w r ts) 2) :
    Labeled r ts (tensor w r ts) (initial w) := by
  refine ⟨hc,hr,h,fun c => hl.symm ▸ (columnCode w c).isLt,fun c => ?_⟩
  norm_num [initial,marked,tensor,Strip.column]

theorem Labeled.hit (h : Labeled r ts T f) (a : Axis) (i : Fin w) :
    Labeled r ts (Film.hit a i T) (toggle a i f) := by
  refine ⟨h.checked,h.size,cap_hit h.cap a i,fun c => h.bound (alter a i c),fun c => ?_⟩
  rw [Film.hit,h.value]
  simp only [marked,signAt,toggle]
  by_cases hx : negative a (c.1 i) = true <;> by_cases hy : (f (alter a i c)).1 = true <;>
    simp [hx,hy]

def allLetters (r : ℕ) (e : Bool) (ts : Slices) (f : Tag w) :=
  symbols r e ts (columnCode w) f

def openLetters (r : ℕ) (e b : Bool) (ts : Slices) (f : Tag w) (x : Bool) :=
  symbols r e ts (hiddenCode w) (f ∘ peek b x)

theorem Labeled.all (h : Labeled r ts T f) (e : Bool) :
    Print r e (columnCode w) T (allLetters r e ts f) :=
  print_words h.size h.checked e _ h.cap f h.bound h.value

theorem Labeled.reveal (h : Labeled r ts T f) (e b x : Bool) :
    Print r e (hiddenCode w) (shown b x T) (openLetters r e b ts f x) :=
  print_words h.size h.checked e _ (cap_shown h.cap b x) (f ∘ peek b x)
    (fun _ => h.bound _) (fun _ => h.value _)

end SquareBand.Film
