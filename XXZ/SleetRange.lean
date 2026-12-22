module

public import XXZ.SleetDrift

/-!
# A direct estimate for signed temporal displacements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

def offset (L N i j k : ℕ) [NeZero N] : Mark L N :=
  i • tick L N + j • east L N false + k • east L N true

theorem offset_eq (L N i j k : ℕ) [NeZero N] :
    offset L N i j k = ((i • (1:Fin N)),(j:Coord L),(k:Coord L)) := by
  ext <;> simp [offset,tick,east,step,project,nsmul_eq_mul]

theorem past_pair (ho : 2 ∣ L+3) (d : Mark L N → Bool)
    (y β : ℝ) (v : Film L N) :
    flux ho (fun m => (dt N*β*y)*Facet.val (d m)) v =
      β*volume L*y*signed d (diff ho (tick L N) v) := by
  unfold flux signed uniform
  simp_rw [mul_assoc (dt N*β*y),← Finset.mul_sum]
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← volume]
  have hp := volume_pos L
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold dt
  field_simp

theorem past_trail (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hc : 128*t ≤ C) (hy : 0 < y) (he : y * R ≤ 1/8) (ho : 2 ∣ L+3)
    {k : ℕ} (hd : dt N*β*k ≤ 2*R) :
    Drift (Frost.law t K β N) (Crown.moment t K 0 β L) (price β L C (y*R)) ho
      (β*volume L * y) (k • tick L N) := by
  intro d
  refine trail (fun v => cycle_nn ht hk (dtpos hb N).le v) (fun e => ?_) d
  have hm (m : Mark L N) : |dt N*β*(y*k)*Facet.val (e m)| ≤ 2*(y*R) := by
    have : 0 ≤ dt N*β*(y*k) := mul_nonneg (dtpos hb N).le (by positivity)
    rw [abs_mul,abs_of_nonneg this,show |Facet.val (e m)| = 1 by cases e m <;> simp [Facet.val],mul_one]
    linear_combination y * hd
  have hr := time_cost ht hk hb hc he ho _ hm
  rw [show flux ho (fun m => dt N*β*(y*k)*Facet.val (e m)) =
      (fun v => β*volume L*(y*k)*signed e (diff ho (tick L N) v)) by
        funext v; exact past_pair ho e (y*k) β v] at hr
  simpa only [mul_assoc,Frost.law] using hr

end XY.Square.Sleet
