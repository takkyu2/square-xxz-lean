module

public import XXZ.SourcesProfile

/-!
# A positive all-site probe of bounded total strength
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}

def flat (L : ℕ) := fun _ : Site L => 1/volume L
def background (L : ℕ) := profile id (flat L) 0 0
def layer (L : ℕ) := tilt id (flat L) 0 0

theorem flat_pos (L : ℕ) (i : Site L) : 0 < flat L i := div_pos one_pos (volume_pos L)

theorem flat_cone (L : ℕ) : Cone (flat L) 0 := fun i => by
  rw [Pi.zero_apply,abs_zero]; exact (flat_pos _ _).le

theorem flat_total (L : ℕ) : amount (flat L) = 2 := by
  simp only [amount,flat,sum_const,nsmul_eq_mul,card_univ]
  change volume L * (2*(1/volume L)) = 2
  field_simp [(volume_pos L).ne']

theorem layer_size (L : ℕ) : Size (layer L) 1 2 := by
  simpa only [layer,flat_total] using tilt_size id (flat_cone L) (u:=0) (by simp)

theorem layer_embed (L : ℕ) : embed (layer L) = background L := by
  simp [layer,tilt_embed,background]

theorem atom_one (σ : Config (Site L)) (i : Site L) :
    atom i (σ i) σ (toggle i σ) = 1 := by
  simp [atom,ladder,toggle]

theorem layer_connect (L : ℕ) : Connect (layer L) := by
  intro σ i
  rw [layer,tilt,Matrix.sum_apply]
  refine sum_pos' (fun j _ => (asymmetric_size _ (cone_aux (flat_cone L j)
    (u:=0) (by simp))).nn σ _) ⟨i,mem_univ _,?_⟩
  simp only [asymmetric,id_eq,Pi.zero_apply,zero_mul,sub_zero,add_zero,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  have h := atom_one σ i
  cases he : σ i
  · rw [he] at h
    exact add_pos_of_pos_of_nonneg (mul_pos (flat_pos ..) (by rw [h]; norm_num))
      (mul_nonneg (flat_pos ..).le (atom_nn ..))
  rw [he] at h
  exact add_pos_of_nonneg_of_pos (mul_nonneg (flat_pos ..).le (atom_nn ..))
    (mul_pos (flat_pos ..) (by rw [h]; norm_num))

theorem blank_herm (L : ℕ) : (background L).IsHermitian := by
  simpa only [background,Complex.ofReal_zero] using profile_herm id (flat L) 0 0

theorem blank_rot (L : ℕ) : Pin.Ready (rot (background L)) :=
  profile_rot id (flat_cone L) Response.disk_zero

theorem blank_ready (L : ℕ) : Pin.Ready (background L) :=
  profile_ready id _ (fun _ => by simp)

end XY.Square.Sources
