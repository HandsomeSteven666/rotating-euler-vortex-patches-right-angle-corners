import VortexM2.PanelTraceCompensate

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ} {η ε : ℝ}

def normalized (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  corrected m F α (Limit.angle L)/(4*Real.pi*L)

theorem height_floor (hl : L ≤ 128) : 1/2^300 ≤ Limit.angle L/2^100 :=
  le_trans (by norm_num) (div_le_div_of_nonneg_right (angle_floor hl)
    (by norm_num : (0:ℝ) ≤ 2^100))

def probe (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  if h : L ∈ Icc (1:ℝ) 128 then
    let d := Limit.angle L
    let q := adaptive (Limit.angle_phase h.1) (height_floor h.2)
    (q.eval (evalDensity snapped m F d) + sampledLong m 24 F d + gain m d (F d)*target m α) /
      (4*Real.pi*L)
  else 0

def noise : ℝ := 2/10^19

theorem noise_bound (hm : m ≤ 3) (hl : 1 ≤ L) :
    factor 24 * price m 24 * (L-1) + 2101/10^21 ≤ noise*(4*Real.pi*L) := by
  have hc : (m:ℝ)*L ≤ 3*L := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hm) (by linarith only [hl])
  have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (show 0 ≤ L by linarith only [hl])
  unfold factor price noise
  linarith only [hc,hl,hp,Nat.cast_nonneg (α:=ℝ) m]

theorem probe_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (α : ℤ) (hl : L ∈ Icc (1:ℝ) 128) :
    |normalized m F α L - probe m F α L| ≤ noise := by
  have hv : 0 < L := zero_lt_one.trans_le hl.1
  obtain ⟨i,x,hx,rfl⟩ := Limit.dyadic 7
    (show L ∈ Icc (1:ℝ) (2^7) from ⟨hl.1,hl.2.trans (by norm_num)⟩) (by decide)
  rw [probe,dif_pos hl,normalized]
  change |corrected _ _ _ _ / _ - discreteValue m 24 F α i x hx / _| ≤ _
  have hp := Real.pi_pos
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*((2:ℝ)^i.val*x)),
    div_le_iff₀ (by positivity)]
  exact (correct_error ht hg hm α i hx).trans (noise_bound hm.2 hl.1)

theorem panel_range (i : Fin 7) (hx : x ∈ Icc (1:ℝ) 2) :
    (2:ℝ)^i.val*x ∈ Icc (1:ℝ) 128 := by
  have hi : (2:ℝ)^i.val ≤ 2^6 := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨Limit.angle_ge i.val hx,(mul_le_mul hi hx.2 (by linarith only [hx.1])
    (by positivity)).trans (by norm_num)⟩

end
end VortexM2.PanelTrace
