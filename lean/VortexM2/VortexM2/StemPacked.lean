import VortexM2.StemTable

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {w v q : ℕ} {u₀ a₀ : ℤ}

theorem limit {b₀ : Block} (hc : Exact field b₀ F) (hm : b₀.cost ≤ 2^123)
    (hx : x ∈ Icc (-1:ℝ) 1) : |F x| ≤ 2^123 := by
  obtain ⟨p,_,hb,hv⟩ := hc
  obtain ⟨z,hz⟩ := Frond.circle hx
  have he := Frond.value_bound p hz.norm
  rw [hv x z hz,norm_mul,norm_pow,hz.norm,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast hb.trans hm)

theorem details (hv : valid w q u₀ = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |(first w:ℝ)/2^120-(u₀:ℝ)/2^120| ≤ 1/2^117 ∧
    |poly w x| ≤ 4 ∧ |poly w x-Frond.approx q x| ≤ 1/2^78 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hh := limit (code_ok w) hv.1.2 hx
  have he := ((code_ok w).plus ((Frond.component_ok q).scale (-(2^34)))).bound hv.2 hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^121)] at hh
  rw [abs_le] at he
  push_cast at he
  refine ⟨distance hv.1.1,by linarith only [hh],?_⟩
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2]

theorem dynamics (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hd : Block.test field 257 (2^133) (defect m i w v a₀) = true) :
    |(m:ℝ)*slope w i t + a₀*frequency i t*evaluated v i t| ≤ 1/2^100 := by
  have he := ((rate_ok w hi).scale (m*2^117)).plus
    (((code_ok (coeff i)).times (code_ok v)).scale a₀)
  have hh := he.bound hd (Frond.position_mem ht)
  rw [Frond.time_eq,abs_le] at hh
  push_cast at hh
  rw [frequency,evaluated,evaluated,abs_le]
  constructor <;> linarith only [hh.1,hh.2]

theorem exact_dynamics (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hd : Block.test field 257 (2^133) (defect m i w v a₀) = true)
    (ha : |(a₀:ℝ)| ≤ 2) (hv : |evaluated v i t| ≤ 4) :
    |(m:ℝ)*slope w i t + a₀*Grove.angle t*evaluated v i t| ≤ 1/2^97 := by
  have hg : |(a₀:ℝ)*(Grove.angle t-frequency i t)*evaluated v i t| ≤ 1/2^98 := by
    rw [abs_mul,abs_mul,abs_sub_comm]
    have he := mul_le_mul ha (frequency_bound hi ht) (abs_nonneg _) (by norm_num)
    exact (mul_le_mul he hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [show (m:ℝ)*slope w i t + a₀*Grove.angle t*evaluated v i t =
    (m:ℝ)*slope w i t+a₀*frequency i t*evaluated v i t +
      a₀*(Grove.angle t-frequency i t)*evaluated v i t by ring]
  exact (abs_add_le _ _).trans ((add_le_add (dynamics hi ht hd) hg).trans (by norm_num))

end
end VortexM2.Stem
