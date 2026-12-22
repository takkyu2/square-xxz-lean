module

public import XXZ.DotsList

/-!
# Gram and reflected forms from linear combinations of operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

variable {α : Type} {M : Type} [Fintype M]

def lin (l : List (α × ℤ)) (v : α → Op M) : Op M :=
  total l fun a => (a.2:ℂ) • v a.1

omit [Fintype M] in
theorem lin_adj (l : List (α × ℤ)) (v : α → Op M) :
    (lin l v)ᴴ = lin l (fun a => (v a)ᴴ) := by
  induction l with
  | nil => simp [lin]
  | cons a l ih => simp only [lin,total_cons,conjTranspose_add,conjTranspose_smul,
      Complex.star_def,map_intCast] at ih ⊢; rw [ih]

theorem lin_twins {I : Type} [Fintype I] {d : Mirror.Cut M I}
    (l : List (α × ℤ)) (v u : α → Op M)
    (hv : ∀ a ∈ l, Twins d (v a.1) (u a.1)) : Twins d (lin l v) (lin l u) := by
  induction l with
  | nil => exact Twins.zero _
  | cons a l ih =>
    have he := (hv a List.mem_cons_self).smul (a.2:ℂ)
    rw [map_intCast] at he
    exact he.add (ih fun b hb => hv b (List.mem_cons_of_mem _ hb))

@[simp] theorem empty_ev (v : Wave M) : ev v 0 = 0 := by simp [ev]

theorem lin_left (v : Wave M) (l : List (α × ℤ)) (F : α → Op M) (G : Op M) :
    (ev v (lin l F * G)).re = total l fun a => (a.2:ℝ) * (ev v (F a.1 * G)).re := by
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    change (ev v (((a.2:ℂ) • F a.1 + lin l F) * G)).re = _
    rw [Matrix.add_mul,Matrix.smul_mul,ev_add,ev_smul,Complex.add_re,ih,total_cons,
      Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]

theorem lin_right (v : Wave M) (l : List (α × ℤ)) (F : Op M) (G : α → Op M) :
    (ev v (F * lin l G)).re = total l fun a => (a.2:ℝ) * (ev v (F * G a.1)).re := by
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    change (ev v (F * ((a.2:ℂ) • G a.1 + lin l G))).re = _
    rw [Matrix.mul_add,Matrix.mul_smul,ev_add,ev_smul,Complex.add_re,ih,total_cons,
      Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]

theorem expand (v : Wave M) (l : List (α × ℤ)) (F G : α → Op M) :
    (ev v (lin l F * lin l G)).re =
      bil l l (fun a b => (ev v (F a * G b)).re) := by
  rw [lin_left,bil]
  exact total_eq fun a _ => by rw [lin_right,← total_mul]; simp only [mul_assoc]

theorem psd_gram (r : Bool) (c) : PSD r (fun w A B => gram w A B c) := by
  intro l _
  apply Eventually.of_forall
  intro w
  let F := fun A => part w A c
  have hh := expand w.ψ l (fun A => (F A)ᴴ) F
  rw [← lin_adj,ev_square,Complex.ofReal_re] at hh
  exact hh ▸ mass_nonneg _

theorem psd_sum {r : Bool} {q k : World → Form Tile} (hq : PSD r q) (hk : PSD r k) :
    PSD r (fun w a b => q w a b + k w a b) := by
  intro l hl
  filter_upwards [hq l hl,hk l hl] with w hw h'
  rw [bil_add]
  exact add_nonneg hw h'

theorem psd_full : PSD false full :=
  psd_sum (psd_sum (psd_gram _ _) (psd_gram _ _)) (psd_gram _ _)

end XY.Square.Dots
