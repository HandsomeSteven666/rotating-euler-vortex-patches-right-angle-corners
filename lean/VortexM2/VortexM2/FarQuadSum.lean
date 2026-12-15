import VortexM2.FarQuadSegment

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def quadrature (F : ℝ → ℝ) (a : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, rule (scaled F (Window.node a j))

theorem cost {n : ℕ} (ha : 0 < a)
    (hi : IntervalIntegrable F volume a (Window.node a n))
    (he : ∀ j < n, let b := Window.node a j; |(∫ u in b..2*b, F u) - rule (scaled F b)| ≤ c) :
    |(∫ u in a..Window.node a n, F u) - quadrature F a n| ≤ (n:ℝ)*c := by
  have hr : a ≤ Window.node a n :=
    (Window.node_zero _).symm.trans_le (Window.node_mono ha (Nat.zero_le _))
  have hj (k : ℕ) (hk : k < n) : IntervalIntegrable F volume
      (Window.node a k) (Window.node a (k+1)) := by
    apply hi.mono_set
    rw [uIcc_of_le (Window.node_mono ha (Nat.le_succ k)),uIcc_of_le hr]
    exact Icc_subset_Icc ((Window.node_zero _).symm.trans_le (Window.node_mono ha (Nat.zero_le _)))
      (Window.node_mono ha hk)
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a:=Window.node a) (n:=n) hj
  rw [Window.node_zero] at hh
  rw [← hh,quadrature,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => he j (Finset.mem_range.mp hj))
  simpa only [Window.step,mul_comm _ (2:ℝ),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    using hm

theorem band {j : ℕ} (hj : j < 57) : Band (Window.node 8 j) := by
  have he : Window.node 8 57 = R := by norm_num [R,Window.node]
  have hp : (0:ℝ) < 8 := by norm_num
  refine ⟨(Window.node_zero _).symm.trans_le (Window.node_mono hp (Nat.zero_le _)),?_⟩
  rw [mul_comm,← Window.step]
  exact (Window.node_mono hp (show j+1 ≤ 57 from hj)).trans_eq he

theorem tail {G : ℝ → ℝ} {M : ℝ} (ha : Disk.audit A = true)
    (hg : Frame (Hol.source A) G M) (hz : z ∈ Flat.chart) :
    let F := Primitive.sectionAt (Hol.source A) z
    |(∫ u in (8:ℝ)..R, F u) - quadrature F 8 57| ≤ 1/10^14 := by
  have ht : Window.node 8 57 = R := by norm_num [R,Window.node]
  have hi := Window.integrable hg hz
  have hm := cost (F:=Primitive.sectionAt (Hol.source A) z) (n:=57)
    (by norm_num : (0:ℝ) < 8)
    (by rw [ht];exact Window.part hi (by constructor <;> norm_num [R]) ⟨rp.le,le_rfl⟩)
    (c:=error 128) (fun _ hj => segment ha (Disk.of_real (Ioc_subset_Icc_self hz)) (band hj))
  rw [ht] at hm
  exact hm.trans (by norm_num [error])

end
end VortexM2.FarQuad
