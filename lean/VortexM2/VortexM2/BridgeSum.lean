import VortexM2.BridgeWindow

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

def reduced (m : ℕ) (P G : ℝ → ℝ) (d : ℝ) :=
  window m G d + scalar m P G (centerZ d)

theorem rate (hm : m = 2 ∨ m = 3) : |Tail.rate m| ≤ 1 := by
  rcases hm with rfl|rfl <;> norm_num [Tail.rate,abs_le]

theorem budget : 600000/R + (70*Tail.cut + (648/R + 10080*Tail.cut)) ≤ (1:ℝ)/10^12 := by
  norm_num [R,Tail.cut]

theorem reduction (hg : Frame P G Y) (hm : m = 2 ∨ m = 3) (h : Tiny d) :
    |Pivot.total m G d - reduced m P G d| ≤ 1/10^12 := by
  have ha := mul_le_mul (rate hm) (change_A hg m h.mem) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at ha
  have hb := shift_error hg h (by omega : 2 ≤ m)
  have hv := Tail.main_error hm h.angle hg.meas hg.cap h.rng h.sub
  have he : 600000*(d/start d) = 600000/R := by
    have hp := h.angle.1
    have hr := rp
    rw [start]
    field_simp
    ring
  rw [he,Tail.mainPart,window_eq hm h] at hv
  have hh := (abs_add_le _ _).trans (add_le_add ha hb)
  have hk := (abs_add_le _ _).trans (add_le_add hv hh)
  refine le_trans ?_ (hk.trans budget)
  rw [reduced,scalar]
  exact le_of_eq (congrArg abs (by ring))

def Trace (m : ℕ) (P G : ℝ → ℝ) (ε M : ℝ) : Prop :=
  Limit.Trace 7 m G ε ∧ ∀ L ∈ Icc 128 M,
    |reduced m P G (Limit.angle L)| + 1/10^12 ≤ ε*(4*Real.pi*L)

theorem trace {ε : ℝ} (hg : Frame P G Y) (hm : m = 2 ∨ m = 3) (ht : Trace m P G ε M)
    (hh : ∀ d ∈ Ioc 0 Real.pi, M ≤ endpointWeight d → |Low.traceF m G d| ≤ ε) :
    ∀ d ∈ Ioc 0 Real.pi, |Low.traceF m G d| ≤ ε := by
  intro d hd
  rcases le_total M (endpointWeight d) with hl|hl
  · exact hh d hd hl
  have hp := zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  rw [Pivot.trace_eq hm hg.meas hg.cap hd,abs_div,
    abs_of_pos (by positivity : 0 < 4*Real.pi*endpointWeight d),div_le_iff₀ (by positivity)]
  rcases le_total (endpointWeight d) 128 with hx|hx
  · exact Limit.extend_trace (by decide) ht.1 hd (hx.trans (by norm_num))
  have he := ht.2 _ ⟨hx,hl⟩
  rw [Limit.at_weight hd.1] at he
  have ha := (abs_sub_abs_le_abs_sub (Pivot.total m G d) (reduced m P G d)).trans
    (reduction hg hm ⟨hd,hx⟩)
  linarith only [ha,he]

end
end VortexM2.Bridge
