import VortexM2.CeilingLower

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}
abbrev Domain := Ceiling.Zone

open Wall

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem precise4 :
    scan (Wall.mul (-1) (Arc.factor (a4.take 20))) (-10290*tick) 10 10 = true ∧
    scan (Wall.mul (-1) (slopePoly (Arc.factor (a4.take 20)))) (-10300*tick) 10 10 = true := by
  decide +kernel

theorem shape4 (hs : s ∈ Ioc 0 Real.pi) :
    graph c4 0 s ≤ 103/100*centerA s := by
  have hz := centerZ_range hs.1 hs.2
  have ht : centerZ s ∈ Icc 0 ((10:ℕ)/((10:ℕ):ℝ)) := by norm_num;exact ⟨hz.1.le,hz.2⟩
  have hh := Wall.upper (l := 10290) precise4.1 (by decide) (by decide) ht
  norm_num at hh
  have he := (abs_le.mp (Arc.tail_value Arc.tail4 (z := centerZ s) ⟨hz.1.le,hz.2⟩)).2
  rw [Arc.value _ ⟨hs.1.le,hs.2⟩,mul_comm]
  apply mul_le_mul_of_nonneg_right _
    ((half_pos hs.1).le.trans (Wall.qrange ⟨hs.1.le,hs.2⟩).1)
  unfold c4
  linarith only [hh,he]

theorem deriv4 (hz : z ∈ Ioo 0 1) : monoExpr c4 z ≤ 106/100 := by
  have ht : z ∈ Icc 0 ((10:ℕ)/((10:ℕ):ℝ)) := by norm_num;exact ⟨hz.1.le,hz.2.le⟩
  have hh := Wall.upper (l := 10300) precise4.2 (by decide) (by decide) ht
  norm_num at hh
  have he := (abs_le.mp (Arc.tail_deriv Arc.tail4 hz)).2
  unfold c4
  linarith only [hh,he]

theorem distance4 (ha : a ∈ Ioc 0 (1/50)) (hb : b ∈ Ioc 0 (1/50)) (hab : a ≤ b) :
    graph c4 0 b - graph c4 0 a ≤ 106/100*(b-a) := by
  have hh := Edge.growth (f := graph c4 0) (g := fun s => 106/100*s) hab (by
    intro s hs
    have h : s ∈ Ioo 0 Real.pi :=
      ⟨ha.1.trans_le hs.1,by linarith [hs.2,hb.2,Real.pi_gt_three]⟩
    refine ⟨_,_,Arc.actual_deriv c4 h,(hasDerivAt_id' s).const_mul _,?_⟩
    have h1 : 0 ≤ 1-s/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr h.2.le)
    have hz : centerZ s ∈ Ioo 0 1 :=
      ⟨(centerZ_range h.1 h.2.le).1,centerZ_lt_one_interior h.1 h.2⟩
    linarith only [mul_le_mul_of_nonneg_left (deriv4 hz) h1,div_nonneg h.1.le Real.pi_pos.le])
  linarith only [hh]

theorem lip4 (hs : s ∈ Ioc 0 (1/50)) (hd : d ∈ Ioc 0 (1/50)) :
    |graph c4 0 d-graph c4 0 s| ≤ 106/100*|s-d| := by
  rw [abs_le]
  constructor
  · rcases le_total d s with h|h
    · linarith only [distance4 hd hs h,le_abs_self (s-d)]
    have h0 := (Arc.one_side Arc.shape4 (s := s) (d := d)
      ⟨hs.1.le,by linarith [hs.2,Real.pi_gt_three]⟩
      ⟨hd.1.le,by linarith [hd.2,Real.pi_gt_three]⟩ h).1
    linarith only [h0,abs_nonneg (s-d)]
  rcases le_total s d with h|h
  · linarith only [distance4 hs hd h,neg_le_abs (s-d)]
  have h0 := (Arc.one_side Arc.shape4 (s := d) (d := s)
    ⟨hd.1.le,by linarith [hd.2,Real.pi_gt_three]⟩
    ⟨hs.1.le,by linarith [hs.2,Real.pi_gt_three]⟩ h).1
  linarith only [h0,abs_nonneg (s-d)]

end
end VortexM2.LongArc
