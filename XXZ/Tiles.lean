module

public import XXZ.Replicate

/-!
# Periodic tilings with independent copies and their one-cell averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Blocks
open Finset
open scoped Fin.CommRing

abbrev Tile (w h : ℕ) := Fin w × Fin h
variable {w h : ℕ} [NeZero w] [NeZero h]

def low (w h : ℕ) [NeZero w] [NeZero h] (x : Cell) : Tile w h := (x.1,x.2)
def high (w h : ℕ) (x : Cell) : Cell := (x.1/w,x.2/h)
def code (w h : ℕ) [NeZero w] [NeZero h] (x : Cell) := (high w h x,low w h x)
def origin (p : Tile w h) : Cell := (p.1.val,p.2.val)
def chunk (w h : ℕ) (x : Cell) : Cell := (w*x.1,h*x.2)

theorem split (w h : ℕ) [NeZero w] [NeZero h] (x : Cell) :
    origin (low w h x) + chunk w h (high w h x) = x := by
  have hw : (w:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne w
  have hh : (h:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  ext <;> simp [origin,low,chunk,high,Fin.val_intCast,
    Int.emod_nonneg _ hw,Int.emod_nonneg _ hh,Int.emod_add_mul_ediv]

theorem injective_code : Function.Injective (code w h) := by
  intro x y e
  exact (split w h x).symm.trans ((congrArg (fun z : Cell × Tile w h =>
    origin z.2 + chunk w h z.1) e).trans (split w h y))

omit [NeZero w] [NeZero h] in
theorem high_origin (p : Tile w h) : high w h (origin p) = 0 := by
  have hw : (p.1.val:ℤ) < w := by exact_mod_cast p.1.isLt
  have hh : (p.2.val:ℤ) < h := by exact_mod_cast p.2.isLt
  ext <;> simp [high,origin,Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hw,
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hh]

theorem low_origin (p : Tile w h) : low w h (origin p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp [low,origin]

theorem code_origin (p : Tile w h) : code w h (origin p) = (0,p) :=
  Prod.ext (high_origin _) (low_origin _)

theorem code_chunk (w h : ℕ) [NeZero w] [NeZero h] (x z : Cell) :
    code w h (x + chunk w h z) = (high w h x + z,low w h x) := by
  have hw : (w:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne w
  have hh : (h:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  apply Prod.ext
  · ext <;> simp [code,chunk,high,Int.add_mul_ediv_left _ _ hw,Int.add_mul_ediv_left _ _ hh]
  apply Prod.ext <;> apply Fin.ext <;> simp only [code,low,chunk,Prod.fst_add,Prod.snd_add,
    Fin.val_intCast,Int.add_mul_emod_self_left]

def tile (ψ : Wave (Tile w h)) : State := fun v => copies ψ (relabel (code w h) v)

theorem tile_local {ψ : Wave (Tile w h)} (hψ : mass ψ = 1) : Local (tile ψ) :=
  by
    intro Y _ f
    simp only [tile,relabel_comp]
    exact valid hψ Y (f.trans ⟨_,injective_code⟩)

theorem tile_period (ψ : Wave (Tile w h)) (z : Cell) (v : Word Cell) :
    tile ψ (relabel (· + chunk w h z) v) = tile ψ v := by
  have he : code w h ∘ (· + chunk w h z) =
      (fun y : Cell × Tile w h => (Equiv.addRight z y.1,y.2)) ∘ code w h := by
    funext x; exact code_chunk w h x z
  rw [tile,relabel_comp,he,← relabel_comp,relabel_index]
  rfl

theorem tile_reduce (ψ : Wave (Tile w h)) (x : Cell) (v : Word Cell) :
    tile ψ (relabel (x + ·) v) = tile ψ (relabel (origin (low w h x) + ·) v) := by
  have e : (x + ·) = (· + chunk w h (high w h x)) ∘ (origin (low w h x) + ·) := by
    funext a
    change x + a = (origin (low w h x) + a) + chunk w h (high w h x)
    rw [add_right_comm,split]
  rw [e,← relabel_comp,tile_period]

def avg (ψ : Wave (Tile w h)) : State :=
  ∑ p : Tile w h, ((Fintype.card (Tile w h):ℝ)⁻¹) •
    (fun v => tile ψ (relabel (origin p + ·) v))

theorem avg_eval (ψ : Wave (Tile w h)) (v : Word Cell) :
    avg ψ v = (Fintype.card (Tile w h):ℂ)⁻¹ * ∑ p : Tile w h, tile ψ (relabel (origin p + ·) v) := by
  simp [avg,Complex.real_smul,mul_sum]

theorem avg_ti {ψ : Wave (Tile w h)} (hψ : mass ψ = 1) : TI (avg ψ) := by
  constructor
  · intro Y _ f
    have e : (fun v => avg ψ (relabel f v)) =
        ∑ p : Tile w h, ((Fintype.card (Tile w h):ℝ)⁻¹) •
        (fun v => tile ψ (relabel ((origin p + ·) ∘ f) v)) := by
      funext v; simp [avg,relabel_comp]
    rw [e]
    apply convex_closedConvexHull.sum_mem (fun _ _ => by positivity)
    · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
    intro p _
    exact tile_local hψ Y (f.trans (Equiv.addLeft (origin p)).toEmbedding)
  intro x v
  rw [avg_eval,avg_eval]
  congr 1
  have e (p : Tile w h) : tile ψ (relabel (origin p + ·) (relabel (x + ·) v)) =
      tile ψ (relabel (origin (p + low w h x) + ·) v) := by
    rw [relabel_comp,show (origin p + ·) ∘ (x + ·) = (origin p + x + ·) from
      funext fun _ => (add_assoc _ _ _).symm,tile_reduce]
    have h₁ : low w h (origin p + x) = p + low w h x := by
      have ha (a b) : low w h (a+b) = low w h a + low w h b := by
        simp [low,Prod.mk_add_mk]
      rw [ha,low_origin]
    rw [h₁]
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addRight (low w h x))
    (fun p => tile ψ (relabel (origin p + ·) v))

end Blocks
end XY.Square
