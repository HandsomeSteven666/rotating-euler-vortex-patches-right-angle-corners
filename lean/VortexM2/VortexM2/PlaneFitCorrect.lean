import VortexM2.PlaneFitFactor

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}
variable {H : Wall.Poly}
open Fine (scale scale_pos)

def correction (Q : ℕ → ℝ) (H : Wall.Poly) (a b : ℝ) (j : ℕ) :=
  a + (1 - Q (Fine.zi j)^2)*factor H b (Fine.param j) (top j)

theorem correction_error (hg : Frame P G Y) (hl : Flat.Lip P) (hq : Accurate P Q)
    (hh : Hol.short H) (hb : |b| ≤ 100) (hj : j < 176) (a : ℝ) :
    |Density.code P H a b (zeta j) - correction Q H a b j| ≤ 1/2^188 := by
  let p := mellinQ P (zeta j)
  let q := Q (Fine.zi j)
  have ht : (1:ℝ)/127 ≤ 1/80 := by norm_num
  have hp : p ∈ Icc (0:ℝ) 2 :=
    Flat.q_bound hg ⟨(zeta_mem hj).1,(zeta_mem hj).2.trans ht⟩
  have hb' := hq (Fine.zi j) ⟨(param_mem hj).1,(param_mem hj).2.trans ht⟩
  have hq' : q ∈ Icc (0:ℝ) 2 := hb'.1
  have hd : |p-q| ≤ 1/2^224 := (abs_sub_le _ (value P (Fine.zi j)) _).trans
    ((add_le_add (center_error hg hl hj) hb'.2).trans (by norm_num))
  have hs : |p^2-q^2| ≤ 4*(1/2^224) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hp.1 hq'.1)]
    exact mul_le_mul (by linarith only [hp.2,hq'.2] : p+q ≤ 4) hd (abs_nonneg _) (by norm_num)
  have hm : |1-p^2| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg p,pow_le_pow_left₀ hp.1 hp.2 2]
  rw [code_eq _ _ _ _ hj,correction,add_sub_add_left_eq_sub]
  let U := factor H b (zeta j) (shift (zeta j) (Real.log R))
  let V := factor H b (Fine.param j) (top j)
  rw [show (1-p^2)*U - (1-q^2)*V = (1-p^2)*(U-V) - (p^2-q^2)*V by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hm (factor_close hh hj b) (abs_nonneg _) (by norm_num))
    (mul_le_mul hs (factor_abs hh hb hj) (abs_nonneg _) (by positivity))).trans (by norm_num)

def evaluate (Q : ℕ → ℝ) (H : Wall.Poly) (a b : ℝ) (j : ℕ) :=
  assembled Q j + correction Q H a b j

theorem evaluate_error (hg : Frame P G Y) (hl : Flat.Lip P) (hq : Accurate P Q)
    (hh : Hol.short H) (hb : |b| ≤ 100) (hj : j < 176) (a : ℝ) :
    |NearQuad.evaluate P H a b (zeta j) - evaluate Q H a b j| ≤ 1/2^77 := by
  rw [NearQuad.evaluate,evaluate,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (assembled_error hg hl hq hj)
    (correction_error hg hl hq hh hb hj a)).trans (by norm_num))

end
end VortexM2.PlaneFit
