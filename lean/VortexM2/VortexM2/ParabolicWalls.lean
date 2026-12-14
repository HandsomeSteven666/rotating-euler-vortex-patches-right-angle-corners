import VortexM2.CapComplete

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
def curve (d : ℝ) := d*(2*Real.pi-d)
def lower (l d : ℝ) := l*curve (clampPhase d)
def upper (u M d : ℝ) := min (lower u d) M
variable {l u : ℝ}

theorem base (hd : d ∈ Icc 0 Real.pi) :
    Real.pi*d ≤ curve d ∧ curve d ≤ 2*Real.pi*d ∧ curve d ≤ Real.pi^2 := by
  unfold curve
  exact ⟨by nlinarith [hd.1,hd.2],by nlinarith [sq_nonneg d],by nlinarith [sq_nonneg (Real.pi-d)]⟩

theorem mono (hl : 0 ≤ l) : Monotone (lower l) := by
  intro a b hab
  have hx := (clampPhase a).2
  have hy := (clampPhase b).2
  have hh : (clampPhase a:ℝ) ≤ clampPhase b := max_le_max le_rfl (min_le_min le_rfl hab)
  apply mul_le_mul_of_nonneg_left _ hl
  change curve (clampPhase a) ≤ curve (clampPhase b)
  unfold curve
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*Real.pi-(clampPhase a:ℝ)-clampPhase b
    by linarith [hx.2,hy.2])]

theorem eval (l : ℝ) (hd : d ∈ Icc 0 Real.pi) : lower l d = l*curve d := by
  rw [lower,show clampPhase d = ⟨d,hd⟩ from clampPhase_at_interval ⟨d,hd⟩]

theorem linear (hl : 0 < l) (hd : d ∈ Ioc 0 Real.pi) : l*Real.pi*d ≤ lower l d := by
  rw [eval l ⟨hd.1.le,hd.2⟩,mul_assoc]
  exact mul_le_mul_of_nonneg_left (base ⟨hd.1.le,hd.2⟩).1 hl.le

theorem cone (hl : 0 < l) (hu : l ≤ u) (hM : l*Real.pi^2 ≤ M) :
    Cone (lower l) (upper u M) M (u*(2*Real.pi)) := by
  have hp := hl.trans_le hu
  have hx : 0 < M := (mul_pos hl (by positivity)).trans_le hM
  have hz (s : ℝ) : 0 ≤ curve (clampPhase s) :=
    (mul_nonneg Real.pi_pos.le (clampPhase s).2.1).trans (base (clampPhase s).2).1
  refine ⟨⟨hx,mono hl.le,(mono hp.le).min monotone_const,fun s => mul_nonneg hl.le (hz s),
    fun _ => min_le_right _ _,?_⟩,by positivity,?_,?_,?_⟩
  · exact fun s => le_min (mul_le_mul_of_nonneg_right hu (hz s))
      ((mul_le_mul_of_nonneg_left (base (clampPhase s).2).2.2 hl.le).trans hM)
  · intro s hs
    refine le_trans (min_le_left _ _) ?_
    rw [eval u ⟨hs.1.le,hs.2⟩,mul_assoc]
    exact mul_le_mul_of_nonneg_left (base ⟨hs.1.le,hs.2⟩).2.1 hp.le
  · rw [upper,eval u ⟨le_rfl,Real.pi_pos.le⟩,curve,zero_mul,mul_zero,min_eq_left hx.le]
  exact fun _ hd => (mul_pos (mul_pos hl Real.pi_pos) hd.1).trans_le (linear hl hd)

structure Slopes (m : ℕ) (l u : ℝ) : Prop where
  pos : 0 < l
  order : l ≤ u
  cap : l*Real.pi^2 ≤ capFor m
  low : ∀ G ∈ strip (lower l) (upper u (capFor m)), ∀ d ∈ Ioc 0 Real.pi,
    G d = l*curve d → 0 < H m G d (l*curve d)
  high : ∀ G ∈ strip (lower l) (upper u (capFor m)), ∀ d ∈ Ioc 0 Real.pi,
    u*curve d < capFor m → G d = u*curve d → H m G d (u*curve d) < 0

theorem closed (hm : 9 ≤ m) (e : Slopes m l u) :
    Vertical.Walls m (lower l) (upper u (capFor m)) (capFor m) (u*(2*Real.pi)) := by
  have w := cone e.pos e.order e.cap
  refine ⟨w,⟨?_,?_⟩,l*Real.pi,mul_pos e.pos Real.pi_pos,fun _ hd => linear e.pos hd⟩
  · intro G hg d hd h
    rw [eval _ ⟨hd.1.le,hd.2⟩] at h
    rw [h]
    exact e.low G hg d hd h
  intro G hg d hd h
  rw [upper,eval _ ⟨hd.1.le,hd.2⟩] at h
  rcases lt_or_ge (u*curve d) (capFor m) with h'|h'
  · rw [min_eq_left h'.le] at h
    rw [h]
    exact e.high G hg d hd h' h
  rw [h,min_eq_right h']
  exact ceiling hm ⟨hd.1.le,hd.2⟩ hg.2.measurable (w.cap hg) (fun _ hs => (interior_height w hg hs).1)

theorem existence (hm : 9 ≤ m) (e : Slopes m l u) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  Vertical.existence (by omega) (closed hm e)
#print axioms existence

end
end VortexM2.Barrier
