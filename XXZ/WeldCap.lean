module

public import XXZ.WeldMove

/-!
# Cylinders for the physical row, with the full correction for blank labels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

open XY.Square.Weld.Frame

variable {N l : ℕ} (b : α → ℕ → ℤ)

def localForm (s t : Rail α n) :=
  trace (p.L (s 0) * spanRows p.step s * p.R (s (Fin.last n)) * (spanRows p.step t)ᴴ)

def upper (k : ℕ) (z : Rail ℤ n) :=
  (∑ s : Rail α n, if rowAt b k s = z then p.localForm s s else 0) + ((n:ℝ)+1)*p.m

theorem cap (g : p.Ready) (F : Frame (p.repaired g) n N l)
    (k : ℕ) (z : Rail ℤ n) (U : Finset (Bar (N+1))) (hw : ∀ x ∈ U, FitsAt l x z) :
    p.Z * (∑ x ∈ U, (p.strip g b N).row k x) ≤ p.upper b k z := by
  have hb := F.weight_bound (paint b) k z U hw
  rw [p.repaired_size g] at hb
  refine le_trans hb ?_
  have he := p.small_loss g n (fun s => if rowAt (paint b) k s = z then 1 else 0)
    (by intro s; split <;> simp)
  have hx (s : Rail α n) : rowAt (paint b) k (normal (I := I) s) = rowAt b k s := rfl
  have hy (s : Rail α n) : (p.repaired g).mix n (normal s) (normal s) = p.localForm s s :=
    p.normal_mix g rfl rfl
  simp only [hx,hy,mul_ite,mul_one,mul_zero] at he
  exact he

theorem upper_shift (g : p.Ready) (F : Frame (p.repaired g) n N l)
    {u : Tape (Bar (n+1))} {U : Tape (Bar (N+1))} (hu : Translates l u U)
    {k : ℕ} (s : Rail α n) (q : Rail ℤ n)
    (he : ∀ i, rowAt b k s i + u k i.castSucc = q i) :
    p.Z * (∑ x ∈ Cylinder N l (rowAt b k s), (p.strip g b N).row k (x+U k)) ≤
      p.upper b k q := by
  have hinj : Function.Injective (fun x => x + U k) := fun _ _ e => add_right_cancel e
  rw [← sum_image (f := (p.strip g b N).row k) hinj.injOn]
  refine p.cap b g F k q _ ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  intro i j hj
  rw [Pi.add_apply,(mem_filter.mp hy).2 i j hj,(hu k).1 i j hj,he]

theorem price (g : p.Ready) (F : Frame (p.repaired g) n N l)
    {u : Tape (Bar (n+1))} {U : Tape (Bar (N+1))} (hu : Translates l u U)
    {k : ℕ} (s : Rail α n) (q : Rail ℤ n)
    (he : ∀ i, rowAt b k s i + u k i.castSucc = q i) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ Cylinder N l (rowAt b k s), weigh t ((p.strip g b N).row k x)
        ((p.strip g b N).row k (x+U k)) ≤
      p.Z⁻¹ * weigh t (p.upper b k (rowAt b k s)) (p.upper b k q) := by
  have hp := p.cap b g F k (rowAt b k s) (Cylinder N l (rowAt b k s))
    (fun _ hx => (mem_filter.mp hx).2)
  have hq := p.upper_shift b g F hu s q he
  have hx := p.posZ g
  rw [show ∀ A B, p.Z⁻¹ * weigh t A B = weigh t (A/p.Z) (B/p.Z) by
    intro A B; unfold weigh; ring]
  exact cylinders ht ((le_div_iff₀ hx).mpr (by rwa [mul_comm]))
    ((le_div_iff₀ hx).mpr (by rwa [mul_comm]))

end Bundle

end XY.Square.Weld
