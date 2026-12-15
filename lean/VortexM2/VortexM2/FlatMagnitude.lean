import VortexM2.FlatTarget

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem large_e (h : Tiny d) (hu : u ∈ Ioc 0 R) (hx : 4 ≤ u) (hp : p ∈ Icc (0:ℝ) 2)
    (hv : v ∈ Icc 0 (5*u)) : u * |M2Tail.euclidean p u v| ≤ 104 := by
  have hd := h.angle.1
  have hs := mul_pos hd hu.1
  have hne : u ≠ 1 := by linarith only [hx]
  have ha : 4*d ≤ d*u := by linarith only [mul_le_mul_of_nonneg_left hx hd.le]
  have ht : d*p ∈ Icc 0 (2*d) :=
    ⟨mul_nonneg hd.le hp.1,by linarith only [mul_le_mul_of_nonneg_left hp.2 hd.le]⟩
  have he : Region d (d*p) (d*u) (d*v) :=
    ⟨h,ht,⟨hs,(mul_le_mul_of_nonneg_left hu.2 hd.le).trans_eq (mul_comm _ _)⟩,
      ⟨mul_nonneg hd.le hv.1,by linarith only [mul_le_mul_of_nonneg_left hv.2 hd.le]⟩,
      by linarith only [ha,hd]⟩
  rw [← scale hd hu.1 hne]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc,plain]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.le).trans ?_
  rw [mul_add,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg two_pos.le ht.1) hs.le),
    ← mul_assoc (d*u) (2*(d*p)/(d*u)),mul_div_cancel₀ _ hs.ne']
  linarith only [far_W he ha,ht.2,
    mul_le_mul_of_nonneg_left (c_bound (d*v/(d*u))) (mul_nonneg two_pos.le ht.1)]

theorem short_e (hu : u ∈ Ioc 0 R) (hne : u ≠ 1) (hx : u ≤ 4) (hp : p ∈ Icc (0:ℝ) 2)
    (hv : v ∈ Icc 0 (5*u)) : u * |M2Tail.euclidean p u v| ≤ 5*hull u := by
  have h0 := hu.1
  have hh : |v-p| ≤ 5*R := abs_le.mpr
    ⟨by linarith only [hp.2,hv.1,big],by linarith only [hv.2,hp.1,hu.2]⟩
  have ha := log_fee h0.ne' (by rw [abs_of_pos h0];linarith only [hu.2,big])
    (v:=v) (by rw [abs_of_nonneg hv.1];linarith only [hu.2,hv.2])
  have hb := log_fee (sub_ne_zero.mpr hne) (u_bounds hu).1 hh
  have hc := log_fee (add_pos h0 zero_lt_one).ne' (u_bounds hu).2 hh
  have hd := mul_le_mul (show |p| ≤ 2 by rw [abs_of_nonneg hp.1];exact hp.2)
    (radial_le h0 v) (abs_nonneg _) two_pos.le
  rw [← abs_mul] at hd
  have hs : |M2Tail.euclidean p u v| ≤ hull u + 4/u := by
    rw [rewrite_e,abs_le,hull]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
      (abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2,(abs_le.mp hd).1,(abs_le.mp hd).2,
      show 4/u=2*(2/u) by ring]
  refine (mul_le_mul_of_nonneg_left hs h0.le).trans ?_
  rw [mul_add,mul_div_cancel₀ _ h0.ne']
  linarith only [hull_lo u,mul_le_mul_of_nonneg_right hx
    (by linarith only [hull_lo u] : 0 ≤ hull u)]

theorem norm_e (h : Tiny d) (hu : u ∈ Ioc 0 R) (hne : u ≠ 1)
    (hp : p ∈ Icc (0:ℝ) 2) (hv : v ∈ Icc 0 (5*u)) :
    u * |M2Tail.euclidean p u v| ≤ 5*hull u := by
  rcases le_total u 4 with hx|hx
  · exact short_e hu hne hx hp hv
  exact (large_e h hu hx hp hv).trans (by linarith only [hull_lo u])

end
end VortexM2.Flat
