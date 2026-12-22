module

public import XXZ.TimeTurn

/-!
# Conjugating imaginary-time derivatives before the thermodynamic limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

variable {T : Op (Site L)}
abbrev EndOp (L : ℕ) := Op (Site L) →ₗ[ℂ] Op (Site L)

def record (m : Expansion.Dual L) (T : Op (Site L)) (B : EndOp L) : Joint :=
  fun u v => m (atSite 0 u * T * B (atSite 0 v))

theorem Executes.record_eq (hr : Executes R U) (m : Expansion.Dual L) (T : Op (Site L))
    (B : EndOp L) (u v : Word Cell) :
    both R (record m T B) u v = m (act U (atSite 0 u) * T * B (act U (atSite 0 v))) := by
  let n := (Expansion.left m (act U (atSite 0 u) * T)).comp B
  have he : (fun w => R (fun p => record m T B p w) u) = readAt 0 n := by
    funext w
    let k := Expansion.right (Expansion.right m (B (atSite 0 w))) T
    exact hr k u
  rw [both,he,hr]
  rfl

def speed (c : Weights) (m : Joint) : Joint := fun u v => -Expansion.layer c (m u) v

theorem speed_eq (c : Weights) (m : Expansion.Dual L) (T : Op (Site L)) :
    speed c (record m T 1) = record (-m) T (adMap (Expansion.total c L)) := by
  funext u v
  have he : record m T 1 u = readAt 0 (Expansion.left m (atSite 0 u * T)) := rfl
  rw [speed,he,Expansion.layer_eq]
  rfl

def zeroSpeed (t K μ : ℝ) := speed (field t K μ 0)

theorem Executes.speed_eq (hr : Executes R U) (hu : IsGate U) (hf : Preserves t K μ U)
    (m : Expansion.Dual L) (T : Op (Site L)) :
    both R (zeroSpeed t K μ (record m T 1)) = zeroSpeed t K μ (both R (record m T 1)) := by
  funext u v
  let n : Expansion.Dual L :=
    { toFun := fun A => m (act U (atSite 0 u) * T * act U A)
      map_add' := fun A B => by rw [act_add,mul_add,map_add]
      map_smul' := fun c A => by rw [act_smul,Matrix.mul_smul,map_smul]; rfl }
  have he : both R (record m T 1) u = readAt 0 n := funext (hr.record_eq m T 1 u)
  rw [zeroSpeed,Time.speed_eq,hr.record_eq,speed,he,Expansion.layer_eq]
  let H := Expansion.total (field t K μ 0) L
  change -m (act U (atSite 0 u) * T * adOp H (act U (atSite 0 v))) =
    -m (act U (atSite 0 u) * T * act U (adOp H (atSite 0 v)))
  rw [adOp,adOp,act_sub,hu.act_mul,hu.act_mul,show act U H = H from hf]

theorem Executes.zero_eq (hr : Executes R U) (hu : IsGate U) (m : Expansion.Dual L)
    (u v : Word Cell) :
    both R (record m 1 1) u v = R (readAt 0 m) (u++v) := by
  rw [hr.record_eq,hr,Expansion.append,hu.act_mul,mul_one]
  rfl

end Time

end XY.Square
