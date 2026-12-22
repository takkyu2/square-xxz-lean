module

public import XXZ.KiteUnion

/-!
# Simultaneous control with a logarithmic price for choosing time samples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable [NeZero n] [NeZero B] {M : Board L N}

theorem samples [Nonempty Y]
    (h : Scale L N n B β d a) (hp : Sleet.Fits p n B)
    (f : Y → Fin p.t.width) (hc : Real.log (Fintype.card Y) ≤ rate B a) :
    Rare (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (rate B a) (oddity p (slices p f) a) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  apply lift h (closed _ _ _)
  let E (k : p.Blocks → Y) (v : Film L N) := ∀ i, p.hit (fails (choice p (f (k i))) a) i v
  refine (Dawn.menu (F:=E) (fun v => cycle_nn ht hk (dtpos h.heat N).le v)
    ?_ (fun k => fixed h hp (f ∘ k))).trans ?_
  · intro v hv
    choose k hk using (fun j => (slices_iff _).mp (hv j))
    exact ⟨k,hk⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Crown.moment_pos ..).le
  unfold size
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (Fintype.card p.Blocks))]

end XY.Square.Kite
