module

public import XXZ.KeelCost

/-!
# The first passage supply off the combined exceptional set
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

theorem supply (hp : Sleet.Fits p M.n B) (hg : holds M p P (M.m-17*M.e))
    (u : Story L N) (H : Mark L N → Prop) (hh : Admissible M u H) :
    Ferry.Supply M.n B M.r.parity u H (fun z => bad M p P B a F (loc p z) u) a (F u H) := by
  intro z he l hr hv
  by_contra! hl
  apply he
  refine .inr ⟨H,hh,z,rfl,l,hr,?_,hl⟩
  intro i hi
  have hx := hv i hi
  refine ⟨hx,hg _ _ ?_ (hh _ hx).1⟩
  intro ht
  exact he (.inl ((Dike.around_mem ..).mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ht⟩,hr.local hp hi⟩))

omit [NeZero N] in
theorem ratio (s : Tower k p q) : q.x.width = 2^k*p.x.width := by
  induction s with
  | unit => simp
  | next h _ ih => rw [ih,h.x,pow_succ,mul_assoc]

theorem length (t : Tower k p M.r) (hp : Sleet.Fits p M.n B) (hr : M.R = M.B^4) :
    M.R = 2^k * B ∧ k ≤ 4*M.k := by
  have he := ratio t
  rw [M.scale.x,hp.x] at he
  have hb : 0 < B := hp.x ▸ NeZero.pos p.x.width
  refine ⟨he,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
  rw [mul_comm 4,pow_mul,← M.scene.size,← hr,he]
  exact Nat.le_mul_of_pos_right _ hb

end XY.Square.Keel
