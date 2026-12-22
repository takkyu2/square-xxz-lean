module

public import XXZ.BandsHole

/-!
# Pointwise certificate data for the folded and symmetrized torus law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}

def horizontal (p : Site L) := fold (rawCoord p.1)
def vertical (p : Site L) := fold (rawCoord p.2)

theorem fold_range (c : Coord L) : fold (rawCoord c) ∈ Set.Icc (0:ℝ) 1 ∧
    (fold (rawCoord c) = 0 ↔ c = 0) := by
  have hc : (c.val:ℝ) < L+3 := by exact_mod_cast c.val_lt
  have hd : rawCoord c < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hn : 0 ≤ rawCoord c := by unfold rawCoord; positivity
  have he : rawCoord c = 0 ↔ c = 0 := by
    rw [rawCoord,div_eq_zero_iff,mul_eq_zero,Nat.cast_eq_zero,ZMod.val_eq_zero,
      or_iff_left (show (L:ℝ)+3 ≠ 0 by positivity),or_iff_right (by norm_num)]
  simp only [fold,Set.mem_Icc]
  rw [← he]
  rcases le_total (rawCoord c) (2-rawCoord c) with h|h
  · rw [min_eq_left h]
    exact ⟨⟨hn,by linarith⟩,Iff.rfl⟩
  rw [min_eq_right h]
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> intro <;> linarith⟩

theorem folded_origin (p : Site L) :
    horizontal p = 0 ∧ vertical p = 0 ↔ p = 0 := by
  rw [horizontal,vertical,(fold_range _).2,(fold_range _).2]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => by simp [h]⟩

theorem gap_max (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (max x y)^2 ≤ 1-dispersion x y := by
  refine le_trans ?_ (gap_bound hx hy)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

structure Sound (M : Moments) (r x y : ℝ) (w : Law) : Prop extends Controls w where
  cost : r ∈ Set.Icc (1/2:ℝ) 3
  left : x ∈ Set.Icc (0:ℝ) 1
  right : y ∈ Set.Icc (0:ℝ) 1
  cap : 0 < max x y → Capped w (r/(8*(1-dispersion x y)))
  one : w (fun e => e^1) = expand M 1 x y
  three : w (fun e => e^3) = expand M 3 x y
  five : w (fun e => e^5) = expand M 5 x y

theorem torus (hl : Even (L+3)) (hL : Fits L) (hk : 1/3 ≤ K) (hu : K ≤ 2)
    (hg : Ground (1/2) K (2*K) L ψ) (p : Site L) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Sound (moments hg a) (1-a+a/K) (horizontal p) (vertical p) (blended hg a p) := by
  have eq (n : ℕ) (hn : Odd n) (hi : Function.Injective (project L ∘ inPatch (disc n))) :
      blended hg a p (fun e => e^n) = expand (moments hg a) n (horizontal p) (vertical p) := by
    rw [radial hl (by norm_num) hg a hn hi]
    simp only [expand,horizontal,vertical,basis_fold,moments,harmonicAt]
  have hx := (fold_range p.1).1
  have hy := (fold_range p.2).1
  refine ⟨controls hl (by linarith) hu hg p ha,mix_cost_range hk hu ha,hx,hy,?_,
    eq 1 (by norm_num) hL.1,eq 3 (by norm_num) hL.2.1,eq 5 (by norm_num) hL.2.2⟩
  intro h
  have hh := (sq_pos_of_pos h).trans_le (gap_max hx hy)
  unfold horizontal vertical at hh ⊢
  rw [dispersion_fold,raw_dispersion] at hh ⊢
  exact infrared hl (by linarith) hg (by linarith) ha.1 ha.2

end XY.Square.Bands
