module

public import XXZ.BandsColor

/-!
# Rotated Perron comparisons on the easy-axis and easy-plane sides
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}

theorem preserve (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (hu : IsGate U)
    (hp : ∀ (φ : Wave (Site L)) (i j : Site L),
      2*t * (spot (U *ᵥ φ) i j .x + spot (U *ᵥ φ) i j .y) + K * spot (U *ᵥ φ) i j .z ≤
      2*t * (spot (U *ᵥ modulus φ) i j .x + spot (U *ᵥ modulus φ) i j .y) +
        K * spot (U *ᵥ modulus φ) i j .z) :
    ∃ φ : Wave (Site L), ∀ i j c, spot ψ i j c = spot (U *ᵥ modulus φ) i j c := by
  let φ := Uᴴ *ᵥ ψ
  have he : U *ᵥ φ = ψ := by rw [show φ = Uᴴ *ᵥ ψ from rfl,mulVec_mulVec,hu.rev,one_mulVec]
  have hu' : mass (U *ᵥ modulus φ) = mass (U *ᵥ φ) := by
    rw [act_norm hu,act_norm hu,mass_modulus]
  have hf : Ground t K (2*K) L (U *ᵥ modulus φ) := by
    refine ⟨hu'.trans (by rw [he,hg.1]),fun v hv => le_trans ?_ (hg.2 v hv)⟩
    rw [← he,energy,energy,box_eq,ev_sum,ev_sum,Complex.re_sum,Complex.re_sum]
    apply sum_le_sum
    rintro ⟨i,c⟩ _
    simp only [indexed,spot_piece hl,hu']
    exact div_le_div_of_nonneg_right
      (neg_le_neg (add_le_add_left (hp φ _ _) _)) (by norm_num)
  refine ⟨φ,fun i j c => ?_⟩
  rw [spot,spot,Poles.unique hl ht hk hg hf]

theorem equal_xy (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (i j : Site L) :
    spot ψ i j .x = spot ψ i j .y := by
  obtain ⟨m,hm⟩ := Poles.has_count hl ht hk hg
  simp [split_x,split_y,links,charged_pair hm]

theorem positive_x (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (i j : Site L) :
    0 ≤ spot ψ i j .x := by
  rw [spot,Poles.unique hl ht hk (hg.modulus ht) hg,← spot]
  exact (abs_nonneg _).trans (spot_bound _ _ _)

theorem easy_axis (hl : Even (L+3)) (ht : 0 < t) (ha : 2*t ≤ K)
    (hg : Ground t K (2*K) L ψ) (i j : Site L) :
    spot ψ i j .x ≤ spot ψ i j .z := by
  have hk : 0 < K := by linarith
  obtain ⟨U,_,hu,_,h,_⟩ := turns L
  have hp := preserve hl ht hk hg hu
  suffices ∃ φ : Wave (Site L), ∀ i j c, spot ψ i j c = spot (U *ᵥ modulus φ) i j c by
    obtain ⟨φ,hφ⟩ := this
    rw [equal_xy hl ht hk hg,hφ,hφ,(h _ _ _).2.1,(h _ _ _).2.2]
    exact (le_abs_self _).trans (spot_bound _ _ _)
  apply hp
  intro φ i j
  rw [(h φ i j).1,(h φ i j).2.1,(h φ i j).2.2,(h _ i j).1,(h _ i j).2.1,(h _ i j).2.2,spot_z]
  linarith only [spot_mod φ i j (by positivity) ha]

theorem easy_plane (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K) (ha : K ≤ 2*t)
    (hg : Ground t K (2*K) L ψ) (i j : Site L) :
    |spot ψ i j .z| ≤ spot ψ i j .x := by
  obtain ⟨_,V,_,hv,_,h⟩ := turns L
  have hp := preserve hl ht hk hg hv
  suffices ∃ φ : Wave (Site L), ∀ i j c, spot ψ i j c = spot (V *ᵥ modulus φ) i j c by
    obtain ⟨φ,hφ⟩ := this
    rw [equal_xy hl ht hk hg,hφ,hφ,(h _ _ _).2.1,(h _ _ _).2.2]
    exact spot_bound _ _ _
  apply hp
  intro φ i j
  rw [(h φ i j).1,(h φ i j).2.1,(h φ i j).2.2,(h _ i j).1,(h _ i j).2.1,(h _ i j).2.2,spot_z]
  linarith only [spot_mod φ i j hk.le ha]

end XY.Square.Bands
