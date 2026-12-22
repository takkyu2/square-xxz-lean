module

public import XXZ.BandsOrbit

/-!
# Sine and cosine rows of the reflected moment problem
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open SwapTail
open Mirror Dots

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {n m : ℕ} {x y z i j : Site L} {A B : Op (Site L)}
  {ι : Type} [Fintype ι] {a : ι → Cell} {s : ι → ℝ}
  {F : Cell → ℝ}

abbrev Note := ℕ × ℕ

def locate (n : ℕ) (v : Note) (c : Bool) : Cell :=
  (n + (v.1:ℤ),if c then -(v.2:ℤ) else v.2)

def phase (b : Bool) : ℝ := if b then -1 else 1

def amp (b : Bool) (s : ι → ℝ) (i : ι × Bool) :=
  s i.1 * (if i.2 then phase b else 1) / 2

def place (n : ℕ) (v : ι → Note) (i : ι × Bool) := locate n (v i.1) i.2

def stripe (n : ℕ) (b : Bool) (F : Cell → ℝ) (v w : Note) : ℝ :=
  let x := 1 + 2*(n:ℤ) + v.1 + w.1
  (F (x,(v.2:ℤ)-w.2) + phase b * F (x,(v.2:ℤ)+w.2))/2

theorem place_large (n : ℕ) (v : ι → Note) :
    ∀ᶠ L in atTop, ∀ i, Inside L n (place n v i) := by
  refine eventually_all.mpr fun i => Inside.large n ?_
  simp [place,locate]

omit [Fintype ι] in
theorem stripe_sum (h : SquareSym F) (n : ℕ) (b : Bool) (v : ι → Note)
    (s : ι → ℝ) (i j : ι) :
    (∑ c, ∑ d, amp b s (i,c) * amp b s (j,d) *
      F (1 + (place n v (i,c)).1 + (place n v (j,d)).1,
        (place n v (i,c)).2 - (place n v (j,d)).2)) =
      s i * s j * stripe n b F (v i) (v j) := by
  let x : ℤ := 1+2*(n:ℤ)+(v i).1+(v j).1
  have hx : 1 + ((n:ℤ)+(v i).1) + (n+(v j).1 : ℤ) = x := by unfold x; ring
  simp only [Fintype.sum_bool,amp,place,locate,ite_true,Bool.false_eq_true,ite_false,hx]
  rw [show -(↑(v i).2:ℤ) - -↑(v j).2 = -((v i).2-(v j).2 : ℤ) by ring,h.flip,
    show -(↑(v i).2:ℤ) - ↑(v j).2 = -((v i).2+(v j).2 : ℤ) by ring,h.flip,sub_neg_eq_add]
  cases b <;> simp only [stripe,x,phase,ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem to_stripe (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) (n : ℕ) (b : Bool) (v : ι → Note) (s : ι → ℝ) :
    checkRP hg q (place n v) (amp b s) f =
      form s (fun i j => stripe n b (coeff hg q f) (v i) (v j)) := by
  simp only [checkRP,form,Fintype.sum_prod_type,across hl ht hg hr]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => stripe_sum (coeff_sym hl ht hg hr q) n b v s i j

end XY.Square.Bands
