module

public import XXZ.ColorRoute
public import XXZ.AtlasCorner
public import XXZ.StripSecant

/-!
# Uniform checkerboard order up to the strong-coupling region and condensate on the easy-plane side
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {ω : State} {i j : ℤ}

theorem plane_lower (h : Secured false i j) (ht : 0 < t) (hk : 0 < K)
    (hK : K < 2*t) (hl : unit i ≤ delta t K) (hu : delta t K ≤ unit j)
    (hw : Minimizes t K (2*K) ω) : 1/1000 ≤ condensate ω := by
  have hd : delta t K ≤ 1 := (div_le_one (by unfold J; positivity : 0 < J t)).mpr hK.le
  have ha : mainAxis false (1/2) (delta t K) := by simpa [mainAxis] using hd
  have he := (h hl hu ha).physical ht hk (main_mem false) hw
  rw [ite_eq_left hK.le,ite_eq_right (not_le.mpr hK),EasyAxis.intensity,Corner.plane_zero ht hk hK hw] at he
  linarith only [he]

theorem plane_order (h : Secured false 950 1000) :
    ∀ t K : ℝ, 0 < t → 19/20 ≤ delta t K → K < 2*t →
    ∀ ω, Minimizes t K (2*K) ω → 1/1000 ≤ condensate ω := by
  intro t K ht hl hK ω hw
  have hk : 0 < K := (div_pos_iff_of_pos_right (show 0 < J t by unfold J; positivity)).mp
    (show 0 < delta t K by linarith only [hl])
  apply plane_lower h ht hk hK _ _ hw
  · norm_num [unit]; linarith only [hl]
  norm_num [unit]
  exact (div_le_one (by unfold J; positivity : 0 < J t)).mpr hK.le

theorem axis_order (h : Secured true 1000 1200) :
    ∀ t K : ℝ, 0 < t → 2*t < K →
      ∀ ω, Minimizes t K (2*K) ω → 1/2000 ≤ bz ω := by
  intro t K ht hK ω hw
  rcases le_total (12*t) (5*K) with hu|hu
  · linarith only [strip_axis ht hu hw]
  have hk : 0 < K := by linarith
  have hd : 1 ≤ delta t K := (one_le_div (by unfold J; positivity : 0 < J t)).mpr hK.le
  have ha : mainAxis true (1/2) (delta t K) := by simpa [mainAxis] using hd
  have hb : delta t K ≤ unit 1200 := by
    apply (div_le_iff₀ (by unfold J; positivity : 0 < J t)).mpr
    norm_num [J,unit]
    linarith only [hu]
  have he := (h (show unit 1000 ≤ delta t K by simpa [unit] using hd) hb ha).physical
    ht hk (main_mem true) hw
  rw [ite_eq_right (not_le.mpr hK),ite_eq_left hK.le,EasyAxis.intensity,EasyAxis.no_bec ht hK hw] at he
  linarith only [he]

end Curves

end XY.Square.Dots.Prism
