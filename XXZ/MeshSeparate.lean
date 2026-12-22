module

public import XXZ.MeshSlope

/-!
# The two exchanged potentials separate all grid points
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}

theorem path (u : ℕ → ℝ) (hu : ∀ i < N, c ≤ u (i+1) - u i)
    {x y : ℕ} (h : x ≤ y) (hy : y < N) :
    c * Nat.dist x y ≤ u y - u x := by
  rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    rw [Nat.cast_succ]
    linarith only [ih (by omega),hu y (by omega)]

theorem path_lower (u : ℕ → ℝ) (hu : ∀ i < N, c ≤ u (i+1) - u i)
    {x y : ℕ} (hx : x < N) (hy : y < N) :
    c * Nat.dist x y ≤ |u x - u y| := by
  rcases le_total x y with hh|hh
  · rw [abs_sub_comm]
    exact (path u hu hh hy).trans (le_abs_self _)
  rw [Nat.dist_comm]
  exact (path u hu hh hx).trans (le_abs_self _)

theorem path_upper (u : ℕ → ℝ) (hu : ∀ i < N, |u (i+1) - u i| ≤ c)
    {x y : ℕ} (hx : x < N) (hy : y < N) :
    |u x - u y| ≤ c * Nat.dist x y := by
  wlog hh : x ≤ y generalizing x y
  · rw [abs_sub_comm,Nat.dist_comm]
    exact this hy hx (by omega)
  have hl := path u (c:=-c) (fun i hi => (abs_le.mp (hu i hi)).1) hh hy
  have hr := path (fun i => -u i) (c:=-c)
    (fun i hi => by linarith only [(abs_le.mp (hu i hi)).2]) hh hy
  rw [abs_le]
  constructor <;> linarith only [hl,hr]

theorem Slope.apart {g : ℕ → ℕ → ℝ} (h : Slope n N c g) (hc : 0 ≤ c)
    (i j : Grid N) (hd : Nat.dist i.2.val j.2.val ≤ Nat.dist i.1.val j.1.val) :
    c/8 * width i j ≤ n * |g i.1 i.2 - g j.1 j.2| := by
  let u := fun x y => (n:ℝ) * g x y
  have ha := path_lower (fun x => u x i.2) (c:=c/4)
    (fun x hx => by simpa only [u,← mul_sub] using h.along x i.2 hx i.2.isLt)
    i.1.isLt j.1.isLt
  have hb := path_upper (u j.1) (c:=c/8) (fun y hy => by
      simpa only [u,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using
        h.across j.1 y j.1.isLt hy)
    i.2.isLt j.2.isLt
  have hh := abs_sub_le (u i.1 i.2) (u j.1 j.2) (u j.1 i.2)
  rw [abs_sub_comm (u j.1 j.2)] at hh
  have hd' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (show 0 ≤ c/8 by positivity)
  rw [width,steps,max_eq_left hd,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,mul_sub]
  unfold u at ha hb hh
  linarith only [ha,hb,hh,hd']

end XY.Square.Mesh
