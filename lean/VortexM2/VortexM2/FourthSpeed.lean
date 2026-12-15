import VortexM2.FourthBox

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

abbrev roof : ℝ := 12/5

theorem potential_lt (ht : t ∈ window) (hm : Measurable G) (hc : Cap G t κ) :
    potential 4 G Real.pi t < height 4 t := by
  obtain ⟨r,hr,h⟩ := dominate (wp ht) hm hc
  rw [rectangle (wp ht) hr] at h
  have he : height 4 t = rectPotential (1/2) t + rectJb (1/2) t := by
    rw [rectJb_eq_sub (by norm_num : (1:ℝ)/2 ≠ 0),height,weight,
      show (2:ℝ)/((4:ℕ):ℝ) = 1/2 by norm_num]
    ring
  rw [Source.potential_eq 4 hm hc Arch.full_mem,one_div,inv_mul_lt_iff₀ (by positivity),he]
  exact h.trans_lt (by linarith only [margin ht hr.1])

theorem fast (e : Cone L U roof κ) (hg : G ∈ strip L U)
    (hs : 0 ≤ H 4 G Real.pi (G Real.pi)) : 1/4 < speed 4 G := by
  let t := G Real.pi
  have ht : t ≤ roof := (interior_height e hg ⟨Real.pi_pos,le_rfl⟩).2
  have hf : flux 4 G ≤ height 4 t := (flux_bounds (by decide : 1 ≤ 4) hg.2.measurable
    (fun _ h1 h2 => (interior_height e hg ⟨h1,h2⟩).1)
    (M := t) (fun _ h => hg.2 h.2)).2
  by_contra! h
  have ha : 1 ≤ flux 4 G := by
    norm_num [speed] at h
    linarith
  have ha' := ha.trans hf
  have hw : Real.exp (-(1/2)*t) ≤ 1/2 := by
    norm_num [height,weight] at ha'
    rw [neg_mul]
    linarith only [ha']
  have hb := (Real.le_log_iff_exp_le (by norm_num)).mpr hw
  rw [one_div,Real.log_inv] at hb
  have ht' : t ∈ window := ⟨by linarith [Real.log_two_gt_d9],ht⟩
  have hc : Cap G t κ := fun s h => ⟨(e.cap hg _ h).1,hg.2 h.2,(e.cap hg _ h).2.2⟩
  have hu := potential_lt ht' hg.2.measurable hc
  have hz : height 4 t * flux 4 G ≤ potential 4 G Real.pi t := sub_nonneg.mp hs
  exact hu.not_le ((le_mul_of_one_le_right (zero_le_one.trans ha') ha).trans hz)

#print axioms fast

end
end VortexM2.Fourth
