module

public import XXZ.WeldCap

/-!
# Evaluating a local seam matrix from entirely ordinary columns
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

variable {C J : Type} [Fintype C] [Fintype J] [DecidableEq J]
  {N l : ℕ} (b : α → ℕ → ℤ)

def localSum (a : C × J → Rail α n) : Mat J :=
  Matrix.of fun i j => ∑ c, p.localForm (a (c,i)) (a (c,j))

omit [Fintype J] [DecidableEq J] in
theorem read_sum (g : p.Ready) {a : C × J → Rail α n} (ha : Keeps a) :
    sumInside (p.repaired g) (normal ∘ a) = p.localSum a := by
  ext i j
  rw [sumInside,localSum,Matrix.of_apply,Matrix.of_apply]
  exact sum_congr rfl fun c _ => p.normal_mix g (ha c i j).1 (ha c i j).2

omit [Fintype C] [Fintype J] [DecidableEq J] [Fintype α] [Fintype I] [DecidableEq I] in
theorem lift_rule {a : C × J → Rail α n} {s} {v k u q}
    (h : Frame.Local b a s v k u q) : Frame.Local (paint (I := I) b) (normal ∘ a) (normal s) v k u q :=
  ⟨h.source,h.shape,h.changeAt⟩

omit [Fintype C] [Fintype J] [DecidableEq J] [Fintype α] [Fintype I] [DecidableEq I] in
theorem lift_ends {a : C × J → Rail α n} (ha : Keeps a) :
    Keeps (normal (I := I) ∘ a) := by
  intro c i j
  exact ⟨congrArg Sum.inl (ha c i j).1,congrArg Sum.inl (ha c i j).2⟩

omit [DecidableEq J] in
theorem scale_fee (d s t c : ℝ) (H A B N K : Mat J) :
    fee s t (d*c) (d • H) A B N K = d * fee s t c H A B N K := by
  simp only [fee,Matrix.smul_mul,trace_smul,smul_eq_mul]
  ring

theorem seam (g : p.Ready) (F : Frame (p.repaired g) n N l)
    {s : Rail α n} {k : ℕ} {v : J → Bool} {a : C × J → Rail α n}
    {u w : Tape (Bar (n+1))} {U W : Tape (Bar (N+1))}
    {D E : Moves J} {t σ : ℝ} {K : Mat J}
    (hb : ∀ x i, b x i = 0 ∨ b x i = 1)
    (ha : Function.Injective a) (hc : Keeps a)
    (hd : Frame.Local b a s v k u D) (he : Frame.Local b a s v k w E)
    (hu : Translates l u U) (hw : Translates l w W)
    (hs : U k = W k) (q : Rail ℤ n)
    (hq : ∀ i, rowAt b k s i + u k i.castSucc = q i)
    (ht : 0 < t) (hσ : 0 < σ) (hk : Kᴴ = -K) (r : ℝ) :
    fee σ r (weigh t (p.upper b k (rowAt b k s)) (p.upper b k q))
        (p.localSum a) D.op E.op (priceInv v t) K ≤
      p.Z * (2 * ∑ x ∈ Cylinder N l (rowAt b k s), (p.strip g b N).cross k x U W) := by
  have hx : ∀ x i, paint (I := I) b x i = 0 ∨ paint b x i = 1 := by
    rintro (x|z) i
    · exact hb x i
    exact Or.inl rfl
  have hh := F.make_gate (paint b) (lift_rule b hd) hu
  have h' := F.make_gate (paint b) (lift_rule b he) hw
  have hr : ∀ c : F.Ext × C, F.windowRow (paint b) (normal s) k c ∈
      Cylinder N l (rowAt b k s) := fun c => F.contains (paint b) (s := normal s) (k := k) hx c
  have hm := Ensemble.booked hh h' (F.insert_injective (normal_injective.comp ha)) hr hs
    ht hσ hk (p.price b g F hu s q hq ht) r
  rw [F.reduced _ _ (lift_ends hc),p.read_sum g hc,p.repaired_size g,scale_fee] at hm
  exact (inv_mul_le_iff₀ (p.posZ g)).mp hm

end Bundle

end XY.Square.Weld
