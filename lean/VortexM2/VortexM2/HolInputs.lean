import VortexM2.HolAnti

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

structure Regular (u : ℝ) : Prop where
  mem : u ∈ Disk.span
  gap : Window.gap ≤ |u-1|

theorem Regular.ne (h : Regular u) : u ≠ 1 :=
  sub_ne_zero.mp (abs_pos.mp (Window.gi.trans_le h.gap))

theorem small (h : ‖X-1‖ ≤ 1/25) : ‖X‖ ≤ 2 := by
  have he := norm_add_le (X-1) 1
  rw [sub_add_cancel,norm_one] at he
  linarith only [h,he]

structure Inputs (u : ℝ) (p q : ℂ) : Prop where
  center : Fit u (u*q)
  minus : Fit (u-1) (u*q-p)
  plus : Fit (u+1) (u*q-p)
  left : Fit (u-1) (-p)
  right : Fit (u+1) (-p)
  last : Fit 1 q
  target : ‖p‖ ≤ 2

theorem inputs (hu : Regular u) (ht : Disk.audit A = true) (hz : Disk.parameter Z) :
    Inputs u (Disk.q A Z) (Disk.sample A u Z) := by
  let p := Disk.q A Z
  let q := Disk.sample A u Z
  have hp : ‖p-1‖ ≤ 1/25 :=
    (Disk.q_error ht (Disk.in_region hz)).trans (by norm_num)
  have hq : ‖q-1‖ ≤ 1/25 := (Disk.sample_le ht hu.mem hz).trans (by norm_num)
  have hw : wedge ((u:ℂ)*q-p) := by
    have hw := (close (Disk.ratio_bound ht hu.mem hu.ne hz)).scale (u-1)
    have hn : (u:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne)
    rw [Disk.ratio,Complex.ofReal_sub,Complex.ofReal_one,mul_div_cancel₀ _ hn] at hw
    exact hw
  have hy : wedge (-p) := by simpa only [wedge,neg_sq] using close hp
  have ha := Disk.positive hu.mem
  have hb : ‖(u:ℂ)*q‖ ≤ 2*R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_comm 2]
    exact mul_le_mul hu.mem.2 (small hq) (norm_nonneg _) rp.le
  have hc : ‖(u:ℂ)*q-p‖ ≤ 4*R :=
    (norm_sub_le _ _).trans ((add_le_add hb (small hp)).trans (by linarith only [big]))
  have hd : ‖-p‖ ≤ 4*R := by rw [norm_neg];exact (small hp).trans (by linarith only [big])
  have hl : |u-1| ≤ 2*R := by rw [abs_le];constructor <;> linarith only [ha,hu.mem.2,big]
  have hr : |u+1| ≤ 2*R := by rw [abs_le];constructor <;> linarith only [ha,hu.mem.2,big]
  have hg : Window.gap ≤ |u+1| := hu.mem.1.trans
    ((le_add_of_nonneg_right zero_le_one).trans (le_abs_self _))
  refine ⟨⟨hu.mem.1.trans (le_abs_self _),?_,(close hq).scale u,?_⟩,
    ⟨hu.gap,hl,hw,hc⟩,⟨hg,hr,hw,hc⟩,⟨hu.gap,hl,hy,hd⟩,⟨hg,hr,hy,hd⟩,
    ⟨?_,?_,close hq,(small hq).trans (by linarith only [big])⟩,small hp⟩
  · rw [abs_of_pos ha]
    linarith only [hu.mem.2,big]
  · exact hb.trans (by linarith only [big])
  · norm_num [Window.gap]
  · rw [abs_one];linarith only [big]

end
end VortexM2.Hol
