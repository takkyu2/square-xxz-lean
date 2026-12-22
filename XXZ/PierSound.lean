module

public import XXZ.PierUniform

/-!
# The uniform moment bound for bounded real space-time probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3)

def Allowed (a : ℝ) (S : Finset (Edge L)) (d : Gate L) :=
  ∃ b h : Edge L → ℝ, RangeOn S a b ∧ RangeOn S a h ∧ d = probe ho b h d.cut d.slots

def bill (t K δ a : ℝ) (S : Fin N → Finset (Edge L)) (D : Fin N → Gate L) :=
  volume L + outlay D δ (fun i => fee t K a (S i) (D i).cut) + 1

def Sound (t K β a : ℝ) (N : ℕ) [NeZero N] :=
  ∀ (S : Fin N → Finset (Edge L)) (D : Fin N → Gate L),
    (∀ i, Allowed ho a (S i) (D i)) → ∀ (E : Story L N → Prop) (r : Story L N → ℝ),
    (∀ u, E u → Realized ho D (dt N * β) u (r u)) →
    Limit (Crown.weight t K (dt N * β)) (Crown.moment t K 0 β L) E
      (fun u => r u - bill t K (dt N * β) a S D)

theorem sound (ht : 0 < t) (hk : 2*t < K) (h₁ : 1 ≤ K) (h₂ : K ≤ 2)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (hb : 0 < β) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Sound ho t K β a N := by
  filter_upwards [simultaneous ho ht hk h₁ h₂ ha ha' hb (inv_pos.mpr hb)] with N hn
  intro _ S D hd E r hr
  apply Ridge.shift.mpr
  let b (i : Fin N) := fee t K a (S i) (D i).cut
  have hg : GoodNorm D t K (dt N * β) (fun i => b i + β⁻¹) := by
    intro i
    obtain ⟨B,H,hB,hH,he⟩ := hd i
    have h := hn (D i).cut (D i).slots (S i) B H hB hH
    rw [add_assoc,← he] at h
    exact h
  have h := Canal.trace _ (dtpos hb N) _ hg
  have hcost : outlay D (dt N * β) (fun i => b i + β⁻¹) =
      outlay D (dt N * β) b + 1 := by
    simp only [outlay,mul_add,add_right_comm (_ * b _) (_ * β⁻¹) _,
      sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc (N:ℝ) (dt N * β),time_total,mul_inv_cancel₀ hb.ne']
  rw [time_total,hcost,← add_assoc] at h
  apply le_trans _ h
  refine sum_le_sum fun u _ => ?_
  split
  · exact Canal.read ho _ ht hk (dtpos hb N) (hr u ‹_›)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => filmValue_nn _ ht hk (dtpos hb N) ..

end XY.Square.Pier
