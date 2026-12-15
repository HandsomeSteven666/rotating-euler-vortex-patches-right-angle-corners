import VortexM2.FastQFold
import VortexM2.FastQCert
import VortexM2.PlaneFitFit

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

open Bridge (Frame P2 P3)
open Fine (scale)
variable {P G : ℝ → ℝ} {Y : ℝ}

def q (c : List ℕ) (n : ℕ) := (run c n:ℝ) / unit

theorem ratio (ht : test A c = true) (ha : Atlas.test A = true)
    (hg : Frame (Hol.source A) G Y) (hx : (n:ℝ) / scale ∈ Ioc (0:ℝ) (1/80)) :
    |mellinQ (Hol.source A) ((n:ℝ)/scale) - q c n| ≤ 1/2^229 := by
  have hp : (0:ℝ) < unit := by unfold unit; positivity
  have he := sub_error (mul_nonneg hp.le (Flat.q_bound hg hx).1) (kernel_error ha ht hx)
  have hb : (unit:ℝ)*mellinQ (Hol.source A) ((n:ℝ)/scale) / unit =
      mellinQ (Hol.source A) ((n:ℝ)/scale) := mul_div_cancel_left₀ _ hp.ne'
  rw [q,← hb,← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right he hp.le).trans (by norm_num [unit])

theorem accurate (ht : test A c = true) (ha : Atlas.test A = true)
    (hg : Frame (Hol.source A) G Y) : PlaneFit.Accurate (Hol.source A) (q c) := by
  intro n hx
  have he := ratio ht ha hg hx
  refine ⟨⟨by unfold q; positivity, ?_⟩, he.trans (by norm_num)⟩
  have hs := (abs_le.mp (hg.bound _ ⟨hx.1.le,hx.2.trans (by norm_num)⟩)).1
  have hm := mul_le_mul_of_nonneg_left hs hx.1.le
  rw [mellinQ] at he
  linarith only [hm,hx.2,(abs_le.mp he).1,show (1:ℝ)/2^229 ≤ 1/10 by norm_num]

theorem two : PlaneFit.Accurate P2 (q c2) := by
  have he : Hol.source Density.a2 = P2 := by rw [Hol.source,Density.original2]
  rw [← he]
  exact accurate (G:=initialNewtonProfile) (Y:=5*Real.pi) test2 Atlas.test2 (by rw [he]; exact Bridge.frame2)

theorem three : PlaneFit.Accurate P3 (q c3) := by
  have he : Hol.source Density.a3 = P3 := by rw [Hol.source,Density.original3]
  rw [← he]
  exact accurate (G:=Solo.F) (Y:=2*Real.pi) test3 Atlas.test3 (by rw [he]; exact Bridge.frame3)

end
end VortexM2.FastQ
