import VortexM2.AtlasPrice

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem sound (ht : test A = true) (hi : i ≤ 16) :
    Disk.weight (vector A i) ≤ 192*base A ∧
      Disk.slope (vector A i) ≤ 4*radius i*base A := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ht
  have he := ht.2 i (by omega)
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq,← pack_vector] at he
  have hp := Disk.pair_eq 97 ((vector_cost hi A).trans_lt ht.1) he.1.1
  rw [hp] at he
  exact ⟨he.1.2,he.2⟩

def point (i : ℕ) (x : ℝ) := (96*x-(center i:ℝ))/(radius i:ℝ)

theorem point_eq (i : ℕ) (x : ℝ) :
    (radius i:ℝ)*point i x = 96*x-(center i:ℝ) := by
  have hp : (radius i:ℝ) ≠ 0 := by exact_mod_cast (radius_pos i).ne'
  rw [point,mul_div_cancel₀ _ hp]

theorem point_step (i : ℕ) (x : ℝ) :
    (offset i:ℝ)+(radius i:ℝ)*point i x = 48*(2*x-1) := by
  rw [point_eq,offset,Int.cast_sub,Int.cast_ofNat]
  ring

theorem next_val (i : ℕ) (X Y : Poly) (x : ℝ) :
    val (next i X Y) (point i x) =
      2*(48*(2*x-1))*val Y (point i x) - 48^2*val X (point i x) := by
  rw [next,sum_val,sum_val,mul_val,mul_val,val,mul_val,← point_step i x]
  push_cast
  ring

end
end VortexM2.Atlas
