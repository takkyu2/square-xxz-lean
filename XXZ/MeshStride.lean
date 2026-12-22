module

public import XXZ.MeshClose
public import XXZ.MeshSamples

/-!
# Passing local control to grids by a stride condition
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}
variable {F G : Network.Point d → ℝ} {q : ι → ℕ}
variable {s a₀ : ι → ℕ} {A B D : ℕ}

def Fits (U : Ultrafilter ι) (s q : ι → ℕ) (A n : ℕ) :=
  ∀ᶠ i in (U : Filter ι), A*n*q i ≤ s i

theorem scaled (h : A*n*k ≤ m) {x y : ℤ} (hx : |x-y| ≤ n) :
    (A:ℤ) * |(k:ℤ)*x-k*y| ≤ m := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Int.natCast_nonneg k)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg k)) (Int.natCast_nonneg A))
  rw [mul_comm (k:ℤ),← mul_assoc]
  exact_mod_cast h

theorem Scale.grid_close (h : Scale d s A c) (hf : Fits U s q A n)
    {x y u v : ℤ} (hx : |x-u| ≤ n) (hy : |y-v| ≤ n) :
    Close d (point d q x y) (point d q u v) c := by
  apply h (fun i => q i*x) (fun i => q i*y) (fun i => q i*u) (fun i => q i*v)
  filter_upwards [hf] with i hi
  exact ⟨scaled hi hx,scaled hi hy⟩

theorem Scale.control (h : Scale d s A c) (hf : Fits U s q A n)
    (hd : Prepared d) (hm : 0 < magnetization p) (hc : c^2 ≤ 2) (hn : N ≤ n) :
    Control d (grid d q N) 1 := by
  refine Close.control hd hm hc fun i j => ?_
  exact h.grid_close hf (x:=i.1.val) (y:=i.2.val) (u:=j.1.val) (v:=j.2.val)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega)

theorem Scale.endpoints (h : Scale d s A c) (hf : Fits U s q A (N+m)) (hc : 0 ≤ c)
    (hu : Potential d F 2) (hp : ∀ᶠ i in (U : Filter ι),
      (A:ℤ) * |(q i:ℤ)*n-a₀ i| ≤ s i)
    (hl : 6*c ≤ F (location d (fun i => a₀ i) 0) - F 0)
    (x y : ℤ) (hx : |x| ≤ N) (hy : |y| ≤ (N:ℤ)+m) :
    3*c ≤ read q F (x+n) y - read q F x y := by
  have hr := h.grid_close hf (x:=x+n) (u:=n) (y:=y) (v:=0)
    (by rw [add_sub_cancel_right,Nat.cast_add]; omega) (by simpa using hy)
  have hl' := h.grid_close hf (x:=x) (u:=0) (y:=y) (v:=0)
    (by rw [sub_zero,Nat.cast_add]; omega) (by simpa using hy)
  have he : Close d (point d q n 0) (location d (fun i => a₀ i) 0) c := by
    apply h (fun i => (q i:ℤ)*n) (fun i => (q i:ℤ)*0) (fun i => a₀ i) 0
    filter_upwards [hp] with i hi
    exact ⟨hi,by simp⟩
  have hz : point d q 0 0 = 0 := by funext i; simp [point,project]
  rw [hz] at hl'
  unfold read
  linarith only [hl,(abs_le.mp (hr.drop hc hu)).1,(abs_le.mp (he.drop hc hu)).1,
    (abs_le.mp (hl'.drop hc hu)).2]

end XY.Square.Mesh
