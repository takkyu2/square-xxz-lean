module

public import XXZ.NetworkTrace

/-!
# A uniform bound on first differences of transverse response
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

def scale (p : Parameters) := ‖((2 / magnetization p : ℝ):ℂ) * Complex.I‖ * 10
def error (p : Parameters) := 4*(4*scale p)

theorem error_nonneg (p : Parameters) : 0 ≤ error p := by unfold error scale; positivity

theorem smooth_real (d : Regime U p) (J : Marks d κ) (hc : Cone X Y) (i : κ) :
    ∃ f, Response.Smooth (scale p) f ∧ ∀ t : ℝ, |t| < 1/2 →
      Sources.transverse d J X (t • Y) i = (f t).re := by
  let c := 2 / magnetization p
  obtain ⟨g,hg,he⟩ := value_shift d J hc 0 (fun a => J a i)
  refine ⟨fun z => ((c:ℂ)*Complex.I)*g z,⟨hg.diff.const_mul _,?_⟩,?_⟩
  · intro z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg.bound _ hz) (norm_nonneg _)
  intro t ht
  dsimp only
  rw [he _ (Curvature.real_in t ht),zero_add,mul_assoc,Complex.re_ofReal_mul,Complex.I_mul_re]
  unfold Sources.transverse transPart c
  ring

theorem axis_zero (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (i : κ) : Sources.transverse d J X 0 i = 0 := by
  have hh := unit_bound d J X 0 i
  rw [h.axis J hm hX] at hh
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

theorem slope_bound (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (hc : Cone X Y) (i : κ) (ht : 0 < t) (hu : t < 1/2) :
    |Sources.transverse d J X (t • Y) i / t - linear d J hX i Y| ≤ error p*t := by
  obtain ⟨f,hf,he⟩ := smooth_real d J hc i
  have hd := Curvature.restore (A:=fun Z => Sources.transverse d J X Z i)
    (X:=0) (Y:=Y) zero_lt_one hf (by simpa only [zero_add,one_smul] using he)
  simp only [zero_add,div_one] at hd
  have hz := he 0 (by norm_num)
  rw [zero_smul,axis_zero h hm J hX,Complex.ofReal_zero] at hz
  have hh := Curvature.secant (x:=t) hf (by rwa [abs_of_pos ht]) ht.ne'
  rw [← hz,sub_zero,abs_of_pos ht] at hh
  rw [linear_eq,hd.deriv,he t (by rwa [abs_of_pos ht])]
  exact hh

end XY.Square.Network
