import VortexM2.NearQuadSum

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

open Window (gap gi part node)
open FarQuad (quadrature error)
variable {G : ℝ → ℝ} {M : ℝ}

def total (F : ℝ → ℝ) :=
  (quadrature F gap 47 + quadrature (fun u => F (1-u)) gap 47) +
  (quadrature (fun u => F (1+u)) gap 48 + quadrature F 2 2)

theorem assembled (ha : Disk.audit A = true) (hg : Frame (Hol.source A) G M)
    (hz : z ∈ Flat.chart) :
    let F := Primitive.sectionAt (Hol.source A) z
    |FarQuad.near F - total F| ≤ 6/10^14 := by
  let F := Primitive.sectionAt (Hol.source A) z
  have ht := Disk.of_real (Ioc_subset_Icc_self hz)
  have he : node gap 47 = 1/2 := by norm_num [node,gap]
  have hf : node gap 48 = 1 := by norm_num [node,gap]
  have hv : node 2 2 = 8 := by norm_num [node]
  have hi : IntervalIntegrable F volume 0 R := Window.integrable hg hz
  have h0 : gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hb : 1-gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hc : 1+gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hh : (1:ℝ)/2 ∈ Icc 0 R := by constructor <;> norm_num [R]
  have hk : (2:ℝ) ∈ Icc 0 R := by constructor <;> norm_num [R]
  have hr : (8:ℝ) ∈ Icc 0 R := by constructor <;> norm_num [R]
  have h1 := cost (c:=error 15000) gi he (part hi h0 hh) (by
    intro j hj
    simpa only [zero_add] using segment ha ht (small (small_nodes hj).1 (small_nodes hj).2))
  have hm := (part hi hb hh).comp_sub_left 1
  rw [show (1:ℝ)-(1-gap)=gap by ring,show (1:ℝ)-1/2=1/2 by norm_num] at hm
  have hp := (part hi hc hk).comp_add_left 1
  rw [show (1:ℝ)+gap-1=gap by ring,show (2:ℝ)-1=1 by norm_num] at hp
  have h2 := cost (F:=fun x => F (1-x)) (c:=error 15000) gi he
    hm (by
      intro j hj
      simpa only [neg_mul,← sub_eq_add_neg] using
        segment ha ht (left (small_nodes hj).1 (small_nodes hj).2))
  have h3 := cost (F:=fun x => F (1+x)) (c:=error 15000) gi hf
    hp
    (fun j hj => segment ha ht (right (right_nodes hj).1 (right_nodes hj).2))
  have h4 := cost (c:=error 15000) two_pos hv (part hi hk hr) (by
    intro j hj
    simpa only [zero_add] using segment ha ht (large (top_nodes hj).1 (top_nodes hj).2))
  rw [intervalIntegral.integral_comp_sub_left F 1,show (1:ℝ)-1/2=1/2 by norm_num] at h2
  rw [intervalIntegral.integral_comp_add_left F 1,show (1:ℝ)+1=2 by norm_num] at h3
  change |FarQuad.near F - total F| ≤ _
  rw [FarQuad.near,← intervalIntegral.integral_add_adjacent_intervals (part hi h0 hh) (part hi hh hb),
    ← intervalIntegral.integral_add_adjacent_intervals (part hi hc hk) (part hi hk hr),total,
    add_sub_add_comm,add_sub_add_comm (∫ u in gap..(1:ℝ)/2, F u),
    add_sub_add_comm (∫ u in 1+gap..(2:ℝ), F u)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
    ((abs_add_le _ _).trans (add_le_add h3 h4))).trans ?_)
  norm_num [error,gap]

end
end VortexM2.NearQuad
