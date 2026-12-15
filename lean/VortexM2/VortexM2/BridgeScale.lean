import VortexM2.BridgeMoments

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

abbrev R := (2:ℝ)^60
def start (d : ℝ) := R*d
def fac (s : ℝ) := 1-s/(2*Real.pi)
def ell (s : ℝ) := 1-Real.log (centerArg s)

structure Tiny (d : ℝ) : Prop where
  angle : d ∈ Ioc 0 Real.pi
  large : 128 ≤ endpointWeight d

theorem big : 64 ≤ R := by norm_num [R]
theorem rp : 0 < R := by unfold R; positivity
theorem Tiny.sub (h : Tiny d) : 64*d ≤ start d := mul_le_mul_of_nonneg_right big h.angle.1.le
theorem Tiny.below (h : Tiny d) : d ≤ start d := by linarith only [h.sub,h.angle.1]
theorem Tiny.mem (h : Tiny d) : start d ∈ Ioc 0 Tail.cut :=
  ⟨mul_pos rp h.angle.1,(mul_le_mul_of_nonneg_left (Tail.tiny h.angle.1 h.large) rp.le).trans
    (by norm_num [R,Tail.cut])⟩
theorem Tiny.rng (h : Tiny d) : start d ∈ Ioc 0 Real.pi := ⟨h.mem.1,h.mem.2.trans near_pi⟩
theorem Tiny.low (h : Tiny d) : d ≤ Tail.cut := h.below.trans h.mem.2

theorem fac_bounds (hs : s ∈ Ioc 0 Real.pi) : fac s ∈ Icc (1/2) 1 := by
  have hp := hs.1
  have hl : s/(2*Real.pi) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hs.2])
  exact ⟨by unfold fac;linarith,sub_le_self _ (by positivity)⟩

theorem fac_log (hs : s ∈ Ioc 0 Real.pi) : |Real.log (fac s)| ≤ s := by
  have hb := fac_bounds hs
  have hp : 0 < fac s := by linarith only [hb.1]
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hu
  rw [abs_of_nonpos (Real.log_nonpos hp.le hb.2)]
  refine hu.trans (sub_le_iff_le_add.mpr ?_)
  rw [inv_le_iff_one_le_mul₀ hp]
  have he : s/(2*Real.pi) ≤ s/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hs.1.le,hs.1]
  have hv : 1-s/2 ≤ fac s := sub_le_sub_left he _
  linarith only [mul_le_mul_of_nonneg_left hb.1 hs.1.le,hv]

theorem split (hs : s ∈ Ioc 0 Real.pi) :
    ell s = 1-Real.log 2-Real.log s-Real.log (fac s)+Real.log Real.pi := by
  have hp := hs.1
  have hv : 0 < fac s := by linarith only [(fac_bounds hs).1]
  change 1-Real.log (2*(s*fac s)/Real.pi) = _
  rw [Real.log_div (by positivity) Real.pi_pos.ne',Real.log_mul two_pos.ne' (by positivity),
    Real.log_mul hp.ne' hv.ne']
  ring

theorem Tiny.ell_low (h : Tiny d) : 127 ≤ ell d := by
  have hl := h.large
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' h.angle.1.ne'] at hl
  rw [split h.angle]
  have hf := fac_bounds h.angle
  linarith only [hl,Real.log_two_lt_d9,Real.log_nonpos
    ((by norm_num : (0:ℝ) ≤ 1/2).trans hf.1) hf.2]

theorem z_eq (hs : s ∈ Ioc 0 Real.pi) : centerZ s = (ell s)⁻¹ := by
  rw [centerZ,if_neg hs.1.ne',ell]

end
end VortexM2.Bridge
