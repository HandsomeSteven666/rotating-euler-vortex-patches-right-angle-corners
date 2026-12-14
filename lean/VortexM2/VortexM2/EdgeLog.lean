import VortexM2.EdgeProduct

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem log_high {u : ℝ} (hu : 1 ≤ u) (h : Real.sinh z ≤ u) :
    z ≤ 9/10+Real.log u := by
  have hh : 49/20 ≤ Real.exp (9/10) := by
    have h' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/10) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  have hv : 0 < u := by linarith
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_log hv]
  by_contra! he
  have hl : 49/20 ≤ Real.exp z := (le_trans hh
    (le_mul_of_one_le_right (Real.exp_pos _).le hu)).trans he.le
  have hi : Real.exp (-z) ≤ 20/49 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hl).trans (by norm_num)
  rw [Real.sinh_eq] at h
  linarith only [he,hi,h,hu,mul_le_mul_of_nonneg_right hh hv.le]

theorem mild (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi) (hv : 0 < v) :
    gainA r v d ≤ d^2/v := by
  have he := growth (f := gainA r v) (g := fun x => x^2/v) hd.1.le (by
    intro x hx
    refine ⟨_,_,dg r hv x,(hasDerivAt_pow 2 x).div_const v,?_⟩
    simpa using (scaled_jump hr ⟨hx.1,hx.2.trans hd.2⟩ hv).1)
  simpa [zero_gain] using he

def major (d v : ℝ) := 2*d*(Real.log d-Real.log v)+6/5*v-d/5

theorem rough (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Ioc 0 Real.pi) (hv : 0 < v) :
    gainA r v d ≤ major d v := by
  have hp := hd.1
  unfold major
  rcases le_total d v with h|h
  · apply (mild hr hd hv).trans
    obtain ⟨_,g,hg,he,hu,_⟩ := mean (pow_pos hp 2) (pow_le_pow_left₀ hp.le h 2)
    have h' : g = v*d := by
      have hu' : g^2 = (v*d)^2 := by rw [he,mul_pow]
      exact (sq_eq_sq₀ hg.le (by positivity)).mp hu'
    rw [h',Real.log_pow,Real.log_pow] at hu
    norm_num at hu
    rw [div_le_iff₀ hv]
    linarith only [hu,mul_le_mul_of_nonneg_left h hv.le]
  let f (x : ℝ) := 2*x*(Real.log x-Real.log v)-x/5
  have he := growth (f := gainA r v) (g := f) h (by
    intro x hx
    have hp' := hv.trans_le hx.1
    refine ⟨_,2*(9/10+(Real.log x-Real.log v)),dg r hv x,?_,?_⟩
    · convert ((((hasDerivAt_id' x).const_mul 2).mul ((Real.hasDerivAt_log hp'.ne').sub_const
        (Real.log v))).sub ((hasDerivAt_id' x).div_const 5)) using 1
      field_simp
      ring
    have hu := log_high ((one_le_div hv).mpr hx.1)
      (scaled_jump hr ⟨hp'.le,hx.2.trans hd.2⟩ hv).2
    rw [Real.log_div hp'.ne' hv.ne'] at hu
    linarith only [hu])
  have hm : gainA r v v ≤ v := by
    refine (mild hr ⟨hv,h.trans hd.2⟩ hv).trans ?_
    rw [div_le_iff₀ hv]; exact le_of_eq (sq v)
  unfold f at he
  linarith only [he,hm]

end
end VortexM2.Edge
