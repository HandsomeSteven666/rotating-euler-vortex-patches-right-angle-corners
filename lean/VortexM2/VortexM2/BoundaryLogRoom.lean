import VortexM2.BoundaryLogGraphLip

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def room (d s : ℝ) := min s |s-d|

theorem Retained.space (hs : Retained d s) : pad d ≤ room d s :=
  le_min hs.start hs.center

theorem phase_room (hd : d ∈ Ioc 0 Real.pi) (hs : Retained d s) :
    Away (room d s) s ∧ Away (room d s) (s-d) ∧ Away (room d s) (s+d) := by
  have hl : room d s ≤ s := min_le_left _ _
  have hh : room d s ≤ |s-d| := min_le_right _ _
  have hp := hs.phase
  refine ⟨⟨by rw [abs_of_pos hp.1];exact hl,?_⟩,⟨hh,?_⟩,⟨?_,?_⟩⟩
  · rw [abs_of_pos hp.1];linarith only [hl,hp.2]
  · rw [abs_le]
    constructor <;> linarith only [hl,hp.1,hp.2,hd.1,hd.2]
  · rw [abs_of_pos (add_pos hp.1 hd.1)]
    linarith only [hl,hd.1]
  rw [abs_of_pos (add_pos hp.1 hd.1)]
  rcases le_total s d with ha|ha
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hh
    linarith only [hh,hd.2]
  rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hh
  linarith only [hh,hp.2]

theorem room_shift (hs : Retained d s) (hx : Away (room d s) x)
    (he : |y-x| ≤ room d s/2) : Away (pad (d/2)) y := by
  have hu := abs_sub_abs_le_abs_sub y x
  have hl := abs_sub_abs_le_abs_sub x y
  rw [abs_sub_comm x y] at hl
  have hh := hs.space
  unfold pad at hh
  unfold Away pad
  constructor <;> linarith only [hx.1,hx.2,hl,hu,hh,he]

structure Lens (d s : ℝ) (Z : ℂ) : Prop where
  site : Retained d s
  close : 2*aperture s*‖Z-s‖ ≤ room d s

theorem Lens.inside (h : Lens d s Z) : ‖Z-s‖ < s/aperture s := by
  have ha : 0 < aperture s := by linarith only [(aperture_range s).1]
  rw [lt_div_iff₀ ha]
  linarith only [h.site.phase.1,h.close,show room d s ≤ s from min_le_left _ _]

theorem Lens.region (h : Lens d s Z) : Atlas.Region s Z := local_region h.site.phase h.inside.le

theorem Lens.motion (h : Lens d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) :
    |Z.re-s|+|(Atlas.graph A Z).im| ≤ room d s/2 := by
  have ha := (Complex.abs_re_le_norm (Z-s))
  have hb := (Complex.abs_im_le_norm _).trans (graph_lip ht hg h.site.phase h.inside)
  rw [Complex.sub_re,Complex.ofReal_re] at ha
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hb
  linarith only [ha,hb,h.close,mul_le_mul_of_nonneg_right (aperture_range s).1 (norm_nonneg (Z-s)),
    norm_nonneg (Z-s)]

end
end VortexM2.BoundaryLog
