module

public import XXZ.DriveSigned

/-!
# Chord lengths and the local kinetic observable
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

def quad (A : Op X) := Aᴴ*A + A*Aᴴ

def chord (x y : X) (v : Wave X) := size (ladder x false - ladder y false) v

theorem size_quad (v : Wave X) (A : Op X) :
    size A v = 2*Pulse.val v (quad A) := by
  rw [size_eq,quad,Pulse.val_add,Pulse.val_square,← Pulse.val_square v Aᴴ,
    conjTranspose_conjTranspose]

theorem quad_h (A : Op X) : (quad A).IsHermitian := by simp [quad,IsHermitian]

theorem quad_site (x : X) : quad (ladder x false) = 1 := by
  rw [quad,ladder_adj,add_comm]
  exact anti_commute _

theorem quad_diff (A B : Op X) :
    quad (A-B) = quad A + quad B - (Aᴴ*B+Bᴴ*A+A*Bᴴ+B*Aᴴ) := by
  simp only [quad,conjTranspose_sub,mul_sub,sub_mul]
  abel

theorem chord_link {x y : X} (h : x ≠ y) (v : Wave X) :
    chord x y v = 4*mass v - 4*Pulse.val v (link x y) := by
  rw [chord,size_quad,quad_diff,quad_site,quad_site]
  simp only [ladder_adj,Bool.not_false,ladder_commute h false true,ladder_commute h.symm false true,
    Pulse.val_sub,Pulse.val_add,Pulse.val_one,link,hop]
  ring

theorem chord_parts (x y : X) (v : Wave X) :
    chord x y v = mass ((pauliX x - pauliX y) *ᵥ v) + mass ((W x-W y) *ᵥ v) := by
  have hx (A B : Op X) : ax (A-B) = ax A - ax B := by
    rw [ax,ax,ax,conjTranspose_sub]; abel
  have hw (A B : Op X) : ay (A-B) = ay A - ay B := by
    rw [ay,ay,ay,conjTranspose_sub,← smul_sub]; congr 1; abel
  rw [chord,Band.size,hx,hw,site_x,site_x,site_w,site_w]

theorem chord_symm (x y : X) (v : Wave X) : chord x y v = chord y x v := by
  by_cases h : x = y
  · rw [h]
  rw [chord_link h,chord_link (Ne.symm h),link,link,add_comm (hop x y)]

theorem x_mass (x : X) (v : Wave X) : mass (pauliX x *ᵥ v) = mass v := by
  rw [← Pulse.val_square,x_adj,x_square,Pulse.val_one]

end XY.Square.Drive
