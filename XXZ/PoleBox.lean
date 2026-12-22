module

public import XXZ.PoleEdge
public import XXZ.RebateTest

/-!
# A centered periodic XXZ Hamiltonian satisfies the cut criterion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Poles

open Matrix Finset Mirror
open scoped ComplexOrder MatrixOrder
open Dots Instrument

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B H : Op X}
  {L : ℕ} {t K u : ℝ} {ψ : Wave (Site L)}

theorem paired (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K) (a b : Bool) (u x : Site L) :
    let y := x + project L (step b)
    let E := piece (X:=Site L) t K (2*K)
    Good (line hl a u) (E x y + E (flip a u x) (flip a u y)) := by
  let y := x + project L (step b)
  let d := line hl a u
  have hn : x ≠ y := neighbor_ne L x b
  by_cases he : near a u x ↔ near a u y
  · by_cases hx : near a u x
    · have hne : (⟨x,hx⟩ : {z // near a u z}) ≠ ⟨y,he.mp hx⟩ :=
        fun e => hn (congrArg Subtype.val e)
      exact Good.twins (inside d hne t K)
    · let i : {z // near a u z} := ⟨flip a u x,(near_flip hl a u _).mpr hx⟩
      let j : {z // near a u z} := ⟨flip a u y,(near_flip hl a u _).mpr (mt he.mpr hx)⟩
      have hi : d.r i = x := flip_sq _ _ x
      have hj : d.r j = y := flip_sq _ _ y
      have hne : i ≠ j := fun e => hn (hi.symm.trans ((congrArg d.r e).trans hj))
      have hh := Good.twins (inside d hne t K)
      rw [hi,hj,add_comm (piece _ _ _ _ _)] at hh
      exact hh
  have hh : flip a u x = y := flip_cross hl a b u x he
  have hj : flip a u y = x := by rw [← hh,flip_sq a u x]
  have hs : Good d (piece t K (2*K) x y) := by
    by_cases hx : near a u x
    · rw [← hh]
      exact spanning d ⟨x,hx⟩ ht hk
    · rw [Momentum.piece_swap,← hj]
      exact spanning d ⟨y,by rwa [← hh,near_flip hl]⟩ ht hk
  change Good d (piece t K (2*K) x y + piece t K (2*K) (flip a u x) (flip a u y))
  rw [hh,hj,Momentum.piece_swap y x]
  exact hs.add hs

theorem sum_image (a b : Bool) (u : Site L) (f : Site L → Site L → Op (Site L))
    (hf : ∀ i j, f i j = f j i) :
    ∑ x, f (flip a u x) (flip a u (x + project L (step b))) =
    ∑ x, f x (x + project L (step b)) := by
  let e := (flip_sq a u).toPerm
  by_cases h : a = b
  · simp only [flip_step,ite_eq_left h]
    let p := project L (step b)
    let g (x : Site L) := f x (x+p)
    convert Equiv.sum_comp (e.trans (Equiv.subRight p)) g using 1
    apply Finset.sum_congr rfl
    intro x _
    change f _ _ = f (flip a u x - p) (flip a u x - p + p)
    rw [sub_add_cancel,hf]
  · simp only [flip_step,ite_eq_right h]
    exact Equiv.sum_comp e (fun x => f x (x + project L (step b)))


theorem whole (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K) (a : Bool) (u : Site L) :
    Good (line hl a u) (hamiltonian t K (2*K) L) := by
  let E := piece (X:=Site L) t K (2*K)
  let H b (x : Site L) := E x (x + project L (step b)) +
    E (flip a u x) (flip a u (x + project L (step b)))
  have h := Good.sum univ (fun b => ∑ x, H b x) (fun b =>
    Good.sum univ (H b) (paired hl ht hk a b u))
  have hh : (∑ b, ∑ x, H b x) = hamiltonian t K (2*K) L + hamiltonian t K (2*K) L := by
    simp only [H,sum_add_distrib,fun b => sum_image a b u E (fun i j => Momentum.piece_swap i j t K)]
    rw [box_eq,Fintype.sum_prod_type,sum_comm]
    rfl
  rw [hh] at h
  convert h.scale (by norm_num : (0:ℝ) ≤ 1/2) using 1
  push_cast
  module

theorem shift (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K) (a : Bool) (u : Site L) (e : ℝ) :
    Good (line hl a u) (shifted t K (2*K) e L) := by
  simpa only [shifted,Complex.ofReal_neg,neg_smul,sub_eq_add_neg] using
    (whole hl ht hk a u).add (Good.scalar _ (-e))

end XY.Square.Poles
