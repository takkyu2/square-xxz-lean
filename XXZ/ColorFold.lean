module

public import XXZ.ColorTurn

/-!
# Projection of symmetric nonnegative forms under involutions on signed words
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

variable {f : Atom → Atom}

abbrev KernelOn := World → Form Atom

structure Rule (r : Style) (q : KernelOn) : Prop where
  pos : ∀ l : List (Atom × ℤ), (∀ a ∈ l, fits r a.1) → ∀ᶠ w in large, 0 ≤ bil l l (q w)
  swap : ∀ (w) {A B}, fits r A → fits r B → q w A B = q w B A

structure Symmetry (r : Style) (q : KernelOn) (f : Atom → Atom) : Prop where
  sq : ∀ {A}, fits r A → f (f A) = A
  ok : ∀ {A}, fits r A → fits r (f A)
  both : ∀ (w) {A B}, fits r A → fits r B → q w (f A) (f B) = q w A B

variable {r : Style} {q : KernelOn} {s : ℤ} {A B : Atom}

theorem Symmetry.either (h : Symmetry r q f) (w) (ha : fits r A) (hb : fits r B) :
    q w (f A) B = q w A (f B) := by
  simpa only [h.sq hb] using h.both w ha (h.ok hb)

def foldQ (q : KernelOn) (f : Atom → Atom) (s : ℤ) : KernelOn :=
  fun w A B => q w A B + (s:ℝ) * q w A (f B)

def twice (l : List (Atom × ℤ)) (f : Atom → Atom) (s : ℤ) :=
  l ++ l.map fun a => (f a.1,s*a.2)

theorem twice_bil (h : Symmetry r q f) (hs : s*s = 1)
    (l : List (Atom × ℤ)) (hl : ∀ a ∈ l, fits r a.1) (w) :
    bil (twice l f s) (twice l f s) (q w) =
      2 * bil l l (foldQ q f s w) := by
  simp only [bil,twice,total_append,total_map,← total_mul,← total_add]
  apply total_eq
  intro a ha
  apply total_eq
  intro b hb
  have he : (s:ℝ)*s = 1 := by exact_mod_cast hs
  rw [h.either w (hl a ha) (hl b hb),h.both w (hl a ha) (hl b hb)]
  simp only [foldQ,Int.cast_mul]
  linear_combination ((a.2:ℝ) * b.2 * q w a.1 b.1) * he

theorem Rule.fold (hq : Rule r q) (h : Symmetry r q f) (hs : s*s = 1) :
    Rule r (foldQ q f s) := by
  constructor
  · intro l hl
    have hot : ∀ a ∈ twice l f s, fits r a.1 := by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hl _ ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact h.ok (hl b hb)
    filter_upwards [hq.pos _ hot] with w hw
    rw [twice_bil h hs l hl] at hw
    exact nonneg_of_mul_nonneg_right hw (by norm_num)
  intro w A B ha hb
  rw [foldQ,foldQ,hq.swap w ha hb,hq.swap w ha (h.ok hb),h.either w hb ha]

theorem Symmetry.fold {k : Atom → Atom} (h : Symmetry r q f) (hk : Symmetry r q k)
    (hc : Function.Commute f k) (s) : Symmetry r (foldQ q k s) f := by
  refine ⟨h.sq,h.ok,?_⟩
  intro w A B ha hb
  have he : k (f B) = f (k B) := by
    exact (hc B).symm
  rw [foldQ,foldQ,h.both w ha hb,he,h.both w ha (hk.ok hb)]

theorem initial (p : Style) : Rule p (Q p) :=
  ⟨positive p,fun w {_ _} a b => symmetric w a b⟩

end XY.Square.Dots.SpinForm
