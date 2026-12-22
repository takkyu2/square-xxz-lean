module

public import XXZ.DotsTwins

/-!
# Spatial symmetries of the reflection-positive boxes at half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}

open scoped ComplexOrder

structure World where
  L : ℕ
  t : ℝ
  ψ : Wave (Site L)
  ht : 0 < t
  hl : Even (L+3)
  K : ℝ
  hk : 0 < K
  hg : Ground t K (2*K) L ψ
  pos : ((Mirror.line hl false 0).pack ψ).PosSemidef

def World.Iso (w : World) := w.K = 2*w.t

theorem World.at_iso (w : World) (hi : w.Iso) :
    Ground w.t (2*w.t) (2*(2*w.t)) w.L w.ψ := by
  rw [← show w.K = 2*w.t from hi]
  exact w.hg

def large : Filter World := comap World.L atTop

theorem from_boxes {p : World → Prop} (hp : ∀ᶠ w in large, p w) :
    ∀ᶠ L in atTop, ∀ w, World.L w = L → p w := by
  obtain ⟨s,hs,h⟩ := hp
  filter_upwards [hs] with L hL w hw
  exact h (show w.L ∈ s by rwa [hw])

variable (w : World)

abbrev point (x : Cell) := project w.L x
abbrev ink (x : Cell) (a : Dye) := spin (point w x) a
abbrev link (x y : Cell) := pair (point w x) (point w y)

theorem paint (x : Cell) : color w.L (point w x) = color w.L 0 * stagger x :=
  by simpa only [zero_add] using color_project w.hl 0 x

def flipX (x : Cell) : Cell := (-x.1,x.2)
def flipY (x : Cell) : Cell := (x.1,-x.2)
def diag (x : Cell) : Cell := (x.2,x.1)
def plus (z x : Cell) := z+x
def wall (x : Cell) : Cell := (-1-x.1,x.2)

theorem flipY_sign (x : Cell) : stagger (flipY x) = stagger x := by
  have h := stagger_sub (x.1,0) (0,x.2)
  have k := stagger_add (x.1,0) (0,x.2)
  simp only [Prod.mk_sub_mk,sub_zero,zero_sub,Prod.mk_add_mk,add_zero,zero_add] at h k
  rw [flipY,h,mul_comm,← k]

theorem diag_sign (x : Cell) : stagger (diag x) = stagger x := by
  simp only [stagger,diag,add_comm x.2]

theorem flipX_sign (x : Cell) : stagger (flipX x) = stagger x := by
  change stagger (diag (flipY (diag x))) = _
  rw [diag_sign,flipY_sign,diag_sign]

def Motion (f : Cell → Cell) : Prop :=
  (∃ e : Equiv.Perm (Site w.L), move e w.ψ = w.ψ ∧ ∀ x, e (point w x) = point w (f x)) ∧
  (∃ s : ℝ, s*s = 1 ∧ ∀ x, stagger (f x) = s * stagger x)

variable {w} {f k : Cell → Cell}

theorem Motion.comp (ha : Motion w f) (hb : Motion w k) : Motion w (f ∘ k) := by
  obtain ⟨⟨e,he,he'⟩,s,hs,hs'⟩ := ha
  obtain ⟨⟨u,hu,hu'⟩,r,hr,hr'⟩ := hb
  refine ⟨⟨u.trans e,?_,fun x => by rw [Equiv.trans_apply,hu',he']; rfl⟩,
    s*r,by rw [mul_mul_mul_comm,hs,hr,one_mul],fun x => by rw [Function.comp_apply,hs',hr',mul_assoc]⟩
  change move e (move u w.ψ) = _
  rw [hu,he]

theorem Motion.id (w) : Motion w _root_.id :=
  ⟨⟨Equiv.refl _,rfl,fun _ => rfl⟩,1,one_mul _,fun _ => (one_mul _).symm⟩

theorem Motion.diagonal (w) : Motion w diag :=
  ⟨⟨exchangeAxes _,w.hg.axes w.ht,fun x => rfl⟩,1,one_mul _,fun x => by rw [one_mul,diag_sign]⟩

theorem Motion.vertical (w) : Motion w flipY := by
  refine ⟨⟨Network.reflect _,w.hg.involution w.ht _ ?_ ?_,fun x => ?_⟩,
    1,one_mul _,fun x => by rw [one_mul,flipY_sign]⟩
  · intro i
    simp [Network.reflect_point]
  · exact congrArg Complex.re ((Network.reflect_sym _ _ _ _).expectation _)
  · simp [Network.reflect_point,point,project,flipY]

theorem Motion.horizontal (w) : Motion w flipX :=
  (diagonal w).comp ((vertical w).comp (diagonal w))

theorem Motion.translate (w) (z) : Motion w (plus z) :=
  ⟨⟨Equiv.addLeft (point w z),w.hg.invariant w.ht _,fun x => (project_add w.L z x).symm⟩,
    stagger z,stagger_unit z,stagger_add z⟩

theorem wall_move (w) : Motion w wall := by
  rw [show wall = plus (-1,0) ∘ flipX by funext x; ext <;> simp [wall,plus,flipX,sub_eq_add_neg]]
  exact (Motion.translate w (-1,0)).comp (Motion.horizontal w)

theorem left_ink (x : Cell) (h : 0 ≤ x.1) (a) :
    ∀ᶠ w in large, Twins (Mirror.line w.hl false 0) (ink w x a) (-ink w (wall x) a) := by
  have hx : ∀ᶠ w in large, 2*x.1.toNat < w.L := tendsto_comap.eventually (eventually_gt_atTop _)
  filter_upwards [hx] with w hw
  have hl : Mirror.near false 0 (point w x) := by
    simp only [Mirror.near,sub_zero,Mirror.side,Mirror.shiftAxis,Bool.false_eq_true,ite_false,
      point,project]
    rw [← Int.toNat_of_nonneg h,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  have he : Mirror.flip false 0 (point w x) = point w (wall x) := by
    simp [Mirror.flip,Mirror.ref,point,project,wall]
  have hc : color w.L (point w (wall x)) = -color w.L (point w x) := by
    rw [paint,paint,show wall x = (-1,0)+flipX x by ext <;> simp [wall,flipX,sub_eq_add_neg],
      stagger_add,flipX_sign,show stagger (-1,0) = -1 by norm_num [stagger]]
    ring
  unfold ink
  rw [← he] at hc ⊢
  exact twins_spin (d:=Mirror.line w.hl false 0) (k:=⟨point w x,hl⟩) hc a

end XY.Square.Dots
