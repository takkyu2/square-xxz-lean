module

public import XXZ.DotsWords
public import XXZ.DotsMotion

/-!
# Signed homogeneous spin tensors in a component basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {x y : Cell} {f : Cell → Cell}

abbrev Pattern := List (Bool × Tint)

def sgn (b : Bool) : ℂ := if b then -1 else 1

def draw (w : World) (u : List Cell) : Pattern → Op (Site w.L)
  | [] => 0
  | (b,a)::s => sgn b • run w (u.zip a) + draw w u s

def cut (n : ℕ) (b : Bool) (s : Pattern) : Bool :=
  s.all fun a => a.2.length == n && charge a.2 == b

variable {s : Pattern} {u : List Cell} {n : ℕ} {b : Bool} {c : Bool × Tint}

theorem cut_cons : cut n b (c::s) = true ↔
    c.2.length = n ∧ charge c.2 = b ∧ cut n b s = true := by
  simp [cut,and_assoc]

theorem sgn_conj (b) : conj (sgn b) = sgn b := by cases b <;> simp [sgn]

theorem Lift.draw_move {e : Equiv.Perm (Site w.L)} (h : Lift w f e g)
    (hs : cut u.length b s) :
    MovesOp e (draw w u s) (factor g b • draw w (u.map f) s) := by
  induction s with
  | nil => intro v; simp [draw,show move e 0 = 0 from rfl]
  | cons c s ih =>
    obtain ⟨hl,hc,hs'⟩ := cut_cons.mp hs
    have hm := h.run_move (u.zip c.2)
    rw [List.map_snd_zip hl.le,hc,← List.zip_map_left] at hm
    rw [draw,draw,smul_add,smul_comm (factor _ _) (sgn _)]
    exact (MovesOp.smul _ hm).add (ih hs')

theorem draw_adj (hs : cut u.length b s) (hu : u.Nodup) :
    ∀ᶠ w in large, (draw w u s)ᴴ = draw w u s := by
  induction s with
  | nil => simp [draw]
  | cons c s ih =>
    obtain ⟨hl,_,hs'⟩ := cut_cons.mp hs
    filter_upwards [run_real (u.zip c.2) (by rw [List.map_fst_zip hl.ge]; exact hu),
      ih hs'] with w hw h'
    rw [draw,conjTranspose_add,conjTranspose_smul,Complex.star_def,sgn_conj,hw,h']

theorem draw_twins (hs : cut u.length b s) (hu : ∀ x ∈ u, 0 ≤ x.1) :
    ∀ᶠ w in large, Twins (Mirror.line w.hl false 0) (draw w u s)
      (((-1:ℂ)^u.length) • draw w (u.map wall) s) := by
  induction s with
  | nil =>
    simp only [draw,smul_zero]
    exact Eventually.of_forall fun _ => Twins.zero _
  | cons c s ih =>
    obtain ⟨hl,_,hs'⟩ := cut_cons.mp hs
    have hh : ∀ x ∈ u.zip c.2, 0 ≤ x.1.1 := fun x hx => hu x.1 (List.of_mem_zip hx).1
    filter_upwards [twin_run _ hh,ih hs'] with w hw h'
    have he := (hw.smul (sgn c.1)).add h'
    rw [sgn_conj,List.length_zip,hl,min_self,smul_comm (sgn _)] at he
    rw [draw,draw,smul_add,List.zip_map_left]
    exact he

def twist (n : ℕ) : ℂ := if n % 2 = 0 then 1 else Complex.I

def art (w : World) (u : List Cell) (s : Pattern) :=
  twist u.length • draw w u s

theorem Lift.art_move {e : Equiv.Perm (Site w.L)} (h : Lift w f e g)
    (hs : cut u.length b s) :
    MovesOp e (art w u s) (factor g b • art w (u.map f) s) := by
  rw [art,art,List.length_map,smul_comm (factor _ _)]
  exact MovesOp.smul _ (h.draw_move hs)

theorem twist_conj (n : ℕ) : conj (twist n) * (-1:ℂ)^n = twist n := by
  rcases Nat.even_or_odd n with h|h
  · simp [twist,Nat.even_iff.mp h,h.neg_one_pow]
  · simp [twist,Nat.odd_iff.mp h,h.neg_one_pow,Complex.conj_I]

theorem art_twins (hs : cut u.length b s) (hu : ∀ x ∈ u, 0 ≤ x.1) :
    ∀ᶠ w in large, Twins (Mirror.line w.hl false 0) (art w u s)
      (art w (u.map wall) s) := by
  filter_upwards [draw_twins hs hu] with w hw
  simpa only [art,List.length_map,smul_smul,twist_conj] using hw.smul (twist u.length)

theorem art_adj (hs : cut u.length b s) (hu : u.Nodup) :
    ∀ᶠ w in large, (art w u s)ᴴ = ((-1:ℂ)^u.length) • art w u s := by
  filter_upwards [draw_adj hs hu] with w hw
  rw [art,conjTranspose_smul,Complex.star_def,hw,smul_smul]
  congr 1
  simpa [mul_comm] using congrArg (starRingEnd ℂ) (twist_conj u.length).symm

end XY.Square.Dots
