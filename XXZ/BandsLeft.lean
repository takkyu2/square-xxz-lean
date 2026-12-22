module

public import XXZ.BandsAlone
public import XXZ.BandsOdd
public import XXZ.DotsWorld

/-!
# The extra distance needed to reflect higher commutators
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

def Inside (L : ℕ) (n : ℕ) (x : Cell) :=
  ∀ y, Close n (project L x) y → Mirror.near false 0 y

theorem Inside.large (n : ℕ) {x : Cell} (hx : (n:ℤ) ≤ x.1) :
    ∀ᶠ L in atTop, Inside L n x := by
  filter_upwards [eventually_gt_atTop (2*(x.1.toNat+n))] with L hL
  rintro y ⟨z,hz,rfl⟩
  rw [← project_add]
  unfold SwapTail.count at hz
  have hp : 0 ≤ (x+z).1 := by rw [Prod.fst_add]; omega
  simp only [Mirror.near,sub_zero,Mirror.side,Mirror.shiftAxis,Bool.false_eq_true,ite_false,project]
  rw [← Int.toNat_of_nonneg hp,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt]
  all_goals rw [Prod.fst_add]; omega

theorem Inside.left {c : Cell} (hh : Inside L (n+1) c) (hl : Even (L+3))
    (ha : Light n (project L c) A) (hs : Alone (line hl false 0) A) :
    Alone (line hl false 0) (adOp (hamiltonian t K (2*K) L) A) := by
  rw [box_eq,sum_ad]
  apply Alone.sum
  rintro ⟨i,b⟩
  let j := i+project L (step b)
  change Alone _ (adOp (piece t K (2*K) i j) A)
  by_cases he : Close (n+1) (project L c) i ∧ Close (n+1) (project L c) j
  · have hne : (⟨i,hh i he.1⟩ : {z // Mirror.near false (0 : Site L) z}) ≠ ⟨j,hh j he.2⟩ :=
      fun e => neighbor_ne L i b (congrArg Subtype.val e)
    have ht := alone_of_pair (Poles.inside (line hl false 0) hne t K)
    exact (ht.mul hs).sub (hs.mul ht)
  rw [ha.edge (next i b) _ _ he]
  exact Alone.zero _

theorem wall_point (c : Cell) : Mirror.flip false 0 (project L c) = project L (Dots.wall c) := by
  simp [Mirror.flip,Mirror.ref,project,Dots.wall]

theorem wall_color (hl : Even (L+3)) (c : Cell) :
    color L (project L (Dots.wall c)) = -color L (project L c) := by
  have hc (x) : color L (project L x) = color L 0 * stagger x := by
    simpa only [zero_add] using color_project hl 0 x
  rw [hc,hc,show Dots.wall c = (-1,0)+Dots.flipX c by ext <;> simp [Dots.wall,Dots.flipX,sub_eq_add_neg],
    stagger_add,Dots.flipX_sign,show stagger (-1,0) = -1 by norm_num [stagger]]
  ring

theorem axis_twins (hl : Even (L+3)) {c : Cell} (hc : Inside L 0 c) (q : Bool) :
    Twins (line hl false 0) (axis q (project L c)) (axis q (project L (Dots.wall c))) := by
  let d := line hl false (0 : Site L)
  let i : {z // Mirror.near false (0 : Site L) z} := ⟨_,hc _ (Close.refl 0 _)⟩
  have hi : d.r i = project L (Dots.wall c) := wall_point c
  cases q
  · have hh := ((Twins.bits d i true).add (Twins.bits d i false)).smul ((1/2:ℝ):ℂ)
    rw [hi,Bool.not_true,Bool.not_false,Complex.conj_ofReal,add_comm (ladder _ false) (ladder _ true)] at hh
    exact hh
  · have hh := (twin_z d i).smul (color L (project L c))
    rw [hi,Complex.conj_ofReal,smul_neg,← neg_smul,← Complex.ofReal_neg,← wall_color hl] at hh
    exact hh

theorem chain_twins (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    {c : Cell} (hc : Inside L n c) (q : Bool) :
    Twins (line hl false 0) (chain t K q (project L c) n)
      (chain t K q (project L (Dots.wall c)) n) := by
  induction n with
  | zero => exact axis_twins hl hc q
  | succ n ih =>
    have hh := ih (fun y hy => hc y (hy.inc (by omega)))
    exact Poles.bridge hh (whole hl ht hk _ _) (hc.left hl (light t K q _ n) (alone_of_pair hh))

end XY.Square.Bands
