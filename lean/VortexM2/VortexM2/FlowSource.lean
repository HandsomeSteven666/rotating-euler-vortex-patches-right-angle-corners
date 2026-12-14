import VortexM2.FlowWall

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

variable {n i : ℕ} {r : Slot} {q : ℚ}

def edge (n i : ℕ) := posX (frac n i)
def funCol (m : ℕ) (s : ℝ) := sourceCol m s (Cell.top m s)
def unit (n : ℕ) := Real.pi/((n:ℝ)^2*10^6)
theorem upos (hn : 0 < n) : 0 < unit n := by unfold unit; positivity
theorem xy (hi : 0 < i) (hin : i ≤ n) : (frac n i:ℝ) ∈ Ioc 0 1 := by
  have hn := hi.trans_le hin
  unfold frac
  push_cast
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hin : (i:ℝ) ≤ n) 2)⟩

theorem dist (n i : ℕ) :
    edge n (i+1)-edge n i = unit n * (2*(i:ℝ)+1)*10^6 := by
  unfold edge posX frac unit
  push_cast
  ring

theorem span (hi : 0 < i) (hin : i ≤ n) : edge n i ∈ Ioc 0 Real.pi := phase (xy hi hin)
theorem zero (n : ℕ) : edge n 0 = 0 := by simp [edge,posX,frac]
theorem finish (hn : 0 < n) : edge n n = Real.pi := by
  unfold edge posX frac
  push_cast
  rw [div_self (by positivity),mul_one]

theorem apart (hn : 0 < n) (i : ℕ) : edge n i < edge n (i+1) := by
  have := upos hn
  rw [← sub_pos,dist]
  positivity

theorem denominator (hq : (q:ℝ) ∈ Ioc 0 1) (hd : posX q ≤ s) (hs : s ≤ Real.pi)
    (h : dOK q r = true) : 0 < baseD r.d ∧ (baseD r.d:ℝ) ≤ 1-Real.cos s := by
  simp only [dOK,decide_eq_true_eq] at h
  have hp : (angle q:ℝ) ∈ Icc 0 (posX q) := by
    unfold angle posX
    push_cast
    have := hq.1
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d6]) hq.1.le⟩
  have hx := hp.2.trans ((phase hq).2)
  have he := rational_cos_taylor_error (q := angle q) 16 (by
    rw [abs_of_nonneg hp.1]; norm_num; linarith [Wedge.pi4])
  have hh := Rat.cast_le (K := ℝ) |>.mpr h.2
  unfold cosTop at hh
  push_cast at hh
  refine ⟨h.1,?_⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hp.1 hs (hp.2.trans hd)
  linarith only [hc,hh,(abs_le.mp he).2]

theorem top_mem (m : ℕ) : Cell.top m ∈ Cell.band m :=
  ⟨⟨(Cell.walls m).order,le_rfl⟩,(Cell.walls m).Umono⟩

theorem fun_int (m : ℕ) : Integrable (funCol m) phaseMeasure := by
  have he (G : ℝ → ℝ) : (fun s => sourceCol m s (G s)) = Source.cols G (Source.V m) := rfl
  unfold funCol
  rw [he]
  have hv : Integrable (Source.V m) (Source.rect (8/5)) := uint_rectangle m _
  exact Source.cols_int (G := Cell.top m) (Monotone.measurable (top_mem m).2)
    ((Cell.walls m).cap (top_mem m)) hv

theorem piece (hm : 1 ≤ m) (hi : 0 < i) (hin : i+1 ≤ n)
    (h : ok m n i r = true) (hs : s ∈ Icc (edge n i) (edge n (i+1))) :
    funCol m s ≤ (⌈score m (baseD r.d) (liftH (frac n (i+1)) r.p) (high r.log)*10^6⌉:ℝ)/10^6 := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hz,hp⟩,hd⟩,hc⟩ := h
  have hl := xy hi (by omega : i ≤ n)
  have hu := xy (show 0 < i+1 by omega) hin
  obtain ⟨hd0,he⟩ := denominator hl hs.1 (hs.2.trans (phase hu).2) hd
  obtain ⟨hH,hc'⟩ := score_ok hm hd0 hc
  have w := Cell.walls m
  have hh : Cell.top m s ∈ Icc 0 (liftH (frac n (i+1)) r.p:ℝ) :=
    ⟨(w.low _).trans (w.order _),(w.Umono hs.2).trans (wall_ok hu hz hp)⟩
  apply (at_source hm (by exact_mod_cast hd0) he hh (by exact_mod_cast hH)).trans
  apply hc'.trans
  rw [le_div_iff₀ (by norm_num)]
  have hx := Rat.cast_le (K := ℝ) |>.mpr (Int.le_ceil
    (score m (baseD r.d) (liftH (frac n (i+1)) r.p) (high r.log)*10^6))
  push_cast at hx
  exact hx
#print axioms piece

end
end VortexM2.Flow
