module

public import XXZ.WeldState

/-!
# Physical one-particle hops from integer row increments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Blocks

variable {w h : ℕ} {s t : Tape (Bar w)} {f : Trial (Bar w)}

def dot (x : Fin (w+1)) : Bar w := fun k => if k = x then 1 else 0

def right (i : Fin w) : Bar w := -dot i.castSucc + dot i.succ

def Drift (p q : Board w h) (u : Tape (Bar w)) :=
  ∀ z : Board w h, u z.2.val z.1 = (if z = q then 1 else 0) - (if z = p then 1 else 0)

theorem drift_h (i : Fin w) (j : Fin (h+2)) :
    Drift (i.castSucc,j) (i.succ,j) (mark j.val (right i)) := by
  rintro ⟨x,y⟩
  by_cases hy : y = j
  · simp [mark,right,hy,dot]; ring
  simp [mark,hy,Fin.val_inj]

theorem drift_v (i : Fin (w+1)) (j k : Fin (h+2)) :
    Drift (i,j) (i,k) (send j.val k.val (dot i)) := by
  rintro ⟨x,y⟩
  simp only [send,Pi.add_apply,mark,Prod.mk.injEq,Fin.val_inj]
  split <;> split <;> simp only [Pi.neg_apply,Pi.zero_apply,dot] <;> split_ifs <;> grind

variable {p q : Board w h} {u : Tape (Bar w)}

theorem swap_move (hl : f.Legal) (hs : s ∈ f.live) (ht : s + u ∈ f.live)
    (hp : p ≠ q) (hd : Drift p q u) :
    look h s p = true ∧ look h s q = false ∧
      look h s ∘ Equiv.swap p q = look h (s + u) := by
  have h₀ (z : Board w h) := ((hl s hs).1 z.2.val).1 z.1
  have h₁ (z : Board w h) := ((hl (s+u) ht).1 z.2.val).1 z.1
  have hl₁ : s p.2.val p.1 = 1 ∧ (s+u) p.2.val p.1 = 0 := by
    have e := h₁ p
    simp only [Pi.add_apply,hd p,ite_eq_right hp,ite_true] at e ⊢
    have := h₀ p
    omega
  have hr₁ : s q.2.val q.1 = 0 ∧ (s+u) q.2.val q.1 = 1 := by
    have e := h₁ q
    simp only [Pi.add_apply,hd q,ite_eq_right hp.symm,ite_true] at e ⊢
    have := h₀ q
    omega
  refine ⟨by simp [look,hl₁],by simp [look,hr₁],?_⟩
  funext z
  by_cases hx : z = p
  · subst z
    rw [Function.comp_apply,Equiv.swap_apply_left]
    simp only [look,hr₁.1,hl₁.2]
  by_cases hy : z = q
  · subst z
    rw [Function.comp_apply,Equiv.swap_apply_right]
    simp only [look,hl₁.1,hr₁.2]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hx hy]
  simp only [look,Pi.add_apply,hd z,ite_eq_right hx,ite_eq_right hy,sub_self,add_zero]

theorem bridge (hf : f.Fits h) (hl : f.Legal) (hp : p ≠ q) (hd : Drift p q u) :
    f.jump u ≤ pair (pureMoments (state f h)) p q := by
  let pay := fun σ : Config (Board w h) =>
    if σ p = true ∧ σ q = false then tone f h (σ ∘ Equiv.swap p q) else 0
  have he : pair (pureMoments (state f h)) p q = ∑ s ∈ f.live, f.amp s * pay (look h s) := by
    rw [pair_pure,ev,Complex.re_sum,← tone_sum hf hl (fun σ r => r * pay σ) (by simp)]
    refine sum_congr rfl fun σ _ => ?_
    rw [hop_action hp]
    unfold pay
    split <;> simp [state]
  rw [he]
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (f.nn _)
  by_cases ht : s + u ∈ f.live
  · obtain ⟨hlp,hlq,he⟩ := swap_move hl hs ht hp hd
    simp only [pay,hlp,hlq,and_self,ite_true,he,tone_at hf hl ht,le_refl]
  rw [f.dead ht]
  exact ite_nonneg (tone_nn _ _ _) le_rfl

theorem bridge_h (hf : f.Fits h) (hl : f.Legal) (i : Fin w) (j : Fin (h+2)) :
    f.jump (mark j.val (right i)) ≤ pair (tile (state f h)) (origin (i.castSucc,j))
      (origin (i.castSucc,j) + step false) := by
  rw [show origin (i.castSucc,j) + step false = origin (i.succ,j) by ext <;> simp [origin,step],
    tile_pair]
  exact bridge hf hl (by simp [Fin.ext_iff]) (drift_h i j)

theorem bridge_v (hf : f.Fits h) (hl : f.Legal) (i : Fin (w+1)) (j : Fin (h+2))
    (hj : j.val+1 < h+2) :
    f.jump (send j.val (j.val+1) (dot i)) ≤ pair (tile (state f h)) (origin (i,j))
      (origin (i,j) + step true) := by
  let k : Fin (h+2) := ⟨j.val+1,hj⟩
  rw [show origin (i,j) + step true = origin (i,k) by ext <;> simp [origin,step,k],tile_pair]
  exact bridge hf hl (by simp [Fin.ext_iff,k]) (drift_v i j k)

end XY.Square.Weld
