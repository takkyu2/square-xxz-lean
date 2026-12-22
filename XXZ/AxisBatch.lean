module

public import XXZ.AxisExtra

/-!
# Simultaneous control of swap and pair-creation terms on a packing
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Switch

open Finset EasyAxis

variable {L : ℕ} {t K s ε : ℝ} {ω η : State} {X : Type} [Fintype X] {m : Table X}
  {p : Config X → ℝ} {f g : Bool ↪ X}

variable [DecidableEq X] {S : Finset (Site L)}

theorem batch_pair (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (K : ℝ) (e : Site L → (Bool ↪ X))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart (e x) (e y)) :
    ∃ q : Config X → ℝ, ProbLaw q ∧
    (∀ f, score t K (2*K) p f -
      3 * scale t K (2*K) * ε * (∑ x ∈ S, XY.contact (e x) f) ≤ score t K (2*K) q f) ∧
    (∀ f, extra (root p) f - 2*ε*(∑ x ∈ S, XY.contact (e x) f) ≤ extra (root q) f) ∧
    (∀ x ∈ S, score t K (2*K) (blend ε p (e x)) (e x) ≤ score t K (2*K) q (e x)) ∧
    (∀ f, (∀ x ∈ S, Apart (e x) f) →
      score t K (2*K) (blend ε p f) f ≤ score t K (2*K) (blend ε q f) f) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp,by simp,by simp,by simp⟩
  | @insert z S hz ih =>
    have hd (x) (hx : x ∈ S) : Apart (e z) (e x) :=
      hs _ (Finset.mem_insert_self z S) _ (Finset.mem_insert_of_mem hx) (by rintro rfl; contradiction)
    obtain ⟨q,hq,hl,he,hg,hk⟩ := ih fun x hx y hy => hs x (Finset.mem_insert_of_mem hx)
      y (Finset.mem_insert_of_mem hy)
    refine ⟨blend ε q (e z),hq.blend hε _,?_,?_,?_,?_⟩
    · intro f
      rw [Finset.sum_insert hz,mul_add,add_comm (_ * XY.contact _ _),← sub_sub]
      exact (sub_le_sub (hl f) le_rfl).trans (contact_loss hq hε ht K (2*K) _ _)
    · intro f
      rw [Finset.sum_insert hz,mul_add,add_comm (_ * XY.contact _ _),← sub_sub]
      exact (sub_le_sub (he f) le_rfl).trans (extra_contact hq hε _ _)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hk _ fun i hi => (hd i hi).symm
      · exact (hg x hx).trans (apart_mono (hd x hx) hq hε ht K (2*K))
    · intro f hf
      have hz' := hf z (Finset.mem_insert_self _ _)
      rw [blend_comm hz']
      exact (hk f fun i hi => hf i (Finset.mem_insert_of_mem hi)).trans
        (apart_mono hz' (hq.blend hε _) hε ht K (2*K))

end XY.Square.Switch
