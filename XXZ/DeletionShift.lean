module

public import XXZ.DeletionSet

/-!
# Absolute excess tests can be translated with the sampled subsets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Deletion

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Strand Crossing SwapTail
open Pulse.Iso

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}
  {E D : Finset (Y × Y)} {F G : Finset Y}
  {R : Config Y → Finset (Y × Y)} {e f : Y × Y} {h : ℝ}
variable {L N b₀ : ℕ} {p q : Parameters} {S T : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}

theorem shift_mean (F : Finset Y) (e : Equiv.Perm Y) (d : Bool) :
    MovesOp e (Cloud.sample (fun i : F => (i:Y)) d)
      (Cloud.sample (fun i : F => e i) d) := by
  rw [Cloud.sample,Cloud.sample,Selection.collective,Selection.collective]
  apply MovesOp.smul
  apply MovesOp.sum (Equiv.refl F)
  intro i
  simpa only [Equiv.refl_apply,relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,mul_one] using
    MovesOp.word e [((i:Y),d)]

theorem shifted (F G : Finset Y) (e : Equiv.Perm Y) (a : ℝ) :
    MovesOp e ((a:ℂ) • (1:Op Y) - pool (F ×ˢ G) (rate F G))
      (Cloud.defect a (Cloud.sample (fun i : F => e i) false)
        (Cloud.sample (fun i : G => e i) false)) := by
  rw [← pool_eq,Cloud.defect,Cloud.sample_adj,Cloud.sample_adj]
  exact ((MovesOp.one e).smul _).sub ((shift_mean F e _).mul (shift_mean G e _))

structure Sized (q : Parameters) (k : ℕ) (r s : ℝ) (F : Finset Y) : Prop where
  pos : F.Nonempty
  count : Cloud.fee q / F.card ≤ s^8
  ample : fine q r s k F.card

theorem located (h : Cloud.Panel p q L b₀ s ε) (hf : Sized q k r s S) (hg : Sized q k r s T)
    (hi : ∀ x ∈ S ∪ T, Cloud.Inside b₀ (o+x))
    (ht : FieldGround q.1 q.2.1 q.2.2 a H L ψ) (he : 2400*ε ≤ r^2)
    (hh : 4*|a| * ‖XY.transverse (Site L)‖ ≤ s^16) (hh' : |a| ≤ 1)
    (hr : 0 < r) (hu : r ≤ 1) :
    quiet (S ×ˢ T) (rate S T) (Cloud.level p) r k ψ := by
  let _ : Nonempty S := hf.pos.to_subtype
  let _ : Nonempty T := hg.pos.to_subtype
  let e := Equiv.addLeft o
  have hs : Cloud.Sampled q b₀ s (fun i : S => e i) :=
    ⟨e.injective.comp Subtype.val_injective,fun i => hi _ (mem_union_left _ i.property),
      by simpa only [Cloud.pop,Fintype.card_coe] using hf.count⟩
  have ht' : Cloud.Sampled q b₀ s (fun i : T => e i) :=
    ⟨e.injective.comp Subtype.val_injective,fun i => hi _ (mem_union_right _ i.property),
      by simpa only [Cloud.pop,Fintype.card_coe] using hg.count⟩
  have hm : FieldGround q.1 q.2.1 q.2.2 a H L (move e ψ) :=
    ⟨(move_mass ..).trans ht.unit,ht.translate_zero o,ht.lower⟩
  intro d hd
  have hp := powers h hs ht' hm he hh hh' hr hu
    (by simpa only [Cloud.pop,Fintype.card_coe] using hf.ample)
    (by simpa only [Cloud.pop,Fintype.card_coe] using hg.ample) hd
  rw [(shifted S T e (Cloud.level p)).pow d ψ,len,move_mass] at hp
  exact hp

end XY.Square.Deletion
