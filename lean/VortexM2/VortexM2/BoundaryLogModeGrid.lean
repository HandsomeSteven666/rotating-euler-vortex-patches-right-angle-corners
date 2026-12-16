import VortexM2.BoundaryLogModeIntegral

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


variable {N : ℕ}

theorem mode_start (ha : a ≤ b) : min (0+pad (a*2^80)) b = a := by
  rw [pad,zero_add,mul_div_cancel_right₀ _ (by norm_num),min_eq_left ha]

theorem mode_end (hn : 0 < n) (hb : b ≤ a*2^N) :
    b ≤ 0+ramp (a*2^80) n (N*n) := by
  rwa [ramp_node hn,pad,zero_add,mul_div_cancel_right₀ _ (by norm_num)]

def modeGrid (ha : 0 < a) (hl : a ≤ b) (hn : 0 < n) (hb : b ≤ a*2^N) : Grid a b :=
  rise (by positivity) hn (mode_start hl) (mode_end hn hb)

theorem mode_rate (ha : 0 < a) (hl : a ≤ b) (hn : 0 < n) (hb : b ≤ a*2^N) :
    (modeGrid ha hl hn hb).Rate 0 n :=
  rise_rate (by positivity) hn (mode_start hl) (mode_end hn hb)

theorem mode_grid_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hh : 0 < h) (hx : h ≤ a) (ha : 0 < a)
    (hl : a ≤ b) (hn : 0 < n) (hb : b ≤ a*2^N) (hp : b ≤ Real.pi) (hj : j ≤ 30)
    (hr : 1056 ≤ n ∨ b ≤ 1/8 ∧ 132 ≤ n ∨ b = a) :
    |(∫ s in a..b, modes m F h s j) -
      (modeGrid ha hl hn hb).eval (fun s => modes m F h s j)| ≤ (b-a)*modeUnit := by
  let q := modeGrid ha hl hn hb
  apply q.mode_cost ht hg hm hh hx hp hj
  intro i hi hw
  have he := mode_rate ha hl hn hb i hi hw
  rw [sub_zero] at he
  have hs := midpoint (a:=q.edge i) hw.le
  rw [Grid.last] at hs
  have hu := hs.2.trans (q.right hi)
  have hc := hs.1
  change (n:ℝ)*q.width i ≤ q.edge i at he
  rcases hr with hn'|⟨hb',hn'⟩|hb'
  · have hf : 1056 ≤ (n:ℝ) := by exact_mod_cast hn'
    have hv := mul_le_mul_of_nonneg_left (aperture_range (Moments.mid (q.edge i) (q.width i))).2 hw.le
    linarith only [hc,hv,he,mul_le_mul_of_nonneg_right hf hw.le]
  · have hf : 132 ≤ (n:ℝ) := by exact_mod_cast hn'
    rw [aperture,if_pos (hu.trans hb')]
    linarith only [hc,he,mul_le_mul_of_nonneg_right hf hw.le]
  have hi' := q.right hi
  have hl' := q.left i
  change 0 < q.edge (i+1)-q.edge i at hw
  linarith only [hi',hl',hw,hb']

end
end VortexM2.BoundaryLog
