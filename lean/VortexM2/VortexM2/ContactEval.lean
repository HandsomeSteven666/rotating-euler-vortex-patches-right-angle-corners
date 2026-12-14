import VortexM2.MixedContact
import VortexM2.RatLogTight

/-! Point evaluation at the two ends of a mixed cell. Certificates for
the polynomial are checked on the whole proposed z interval. -/
open Set
namespace VortexM2.Cell.Eval
open RatInterval Wall

def inside (a b : RatInterval) := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)
def shapeA (a : RatInterval) := a.mul ((point 1).sub (a.div ((point 2).mul pi)))
def argA (a : RatInterval) := ((point 2).mul (shapeA a)).div pi
def denom (a : RatInterval) := (point 1).sub (logGridTight 65 12 (argA a))
def sub (j : ℕ) : RatInterval := ⟨j/10^12,((j:ℚ)+1)/10^12⟩

def checkZ (x : ℚ) (j : ℕ) :=
  let a := point x
  decide (0 < x ∧ 0 < (argA a).lo ∧ (1/2:ℚ) ≤ (argA a).midpoint ∧
    (argA a).midpoint ≤ 3/2 ∧ 0 < (denom a).lo) && inside (denom a).inv (sub j)

def checkP (p : Poly) (j l : ℕ) :=
  test p (l*10^36) (10^12) j &&
  test (Wall.mul (-1) p) (-((l:ℤ)+1)*10^36) (10^12) j

def checkB (a b : RatInterval) (out : RatInterval) :=
  let r := (point (1/4)).mul b
  decide (0 < r.lo ∧ |r.neg.lo|/(17:ℚ) ≤ 1/2 ∧ |r.neg.hi|/(17:ℚ) ≤ 1/2) &&
  inside (a.mul (((point 1).sub (expGrid 64 16 r.neg)).div r)) out

variable {v : ℝ} {a b : RatInterval} {j l : ℕ} {x : ℚ}

theorem cast (ha : a.Encloses v) (h : inside a b = true) : b.Encloses v := by
  simp only [inside,decide_eq_true_eq] at h
  exact ⟨(Rat.cast_le.mpr h.1).trans ha.1,ha.2.trans (Rat.cast_le.mpr h.2)⟩

theorem one : (point 1).Encloses 1 := by simpa using encloses_point 1
theorem two : (point 2).Encloses 2 := by simpa using encloses_point 2

theorem atA (x : ℚ) : (shapeA (point x)).Encloses (centerA x) :=
  encloses_mul (encloses_point x) (encloses_sub one (encloses_div
    (by decide +kernel : 0 < ((point 2).mul pi).lo) (encloses_point x)
    (encloses_mul two encloses_pi)))

theorem atZ (h : checkZ x j = true) : (sub j).Encloses (centerZ x) := by
  simp only [checkZ,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,h1,h2,h3,h4⟩,he⟩ := h
  have ha : (argA (point x)).Encloses (centerArg x) :=
    encloses_div (by decide +kernel : 0 < pi.lo) (encloses_mul two (atA x)) encloses_pi
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  rw [centerZ,if_neg hx'.ne']
  exact cast (encloses_inv h4 (encloses_sub one (logGridTight_sound _ _ ha h1 h2 h3))) he

theorem atP {p : Poly} (h : checkP p j l = true) (hz : (sub j).Encloses v) :
    (sub l).Encloses (P p v) := by
  have hh : v ∈ Icc ((j:ℝ)/↑(10^12:ℕ)) (((j:ℝ)+1)/↑(10^12:ℕ)) := by
    simp only [sub,Encloses,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_add,
      Rat.cast_pow,Rat.cast_ofNat] at hz
    norm_num at hz ⊢
    exact hz
  rw [checkP,Bool.and_eq_true] at h
  have hl := test_ok h.1 (by decide) hh
  have hu := test_ok h.2 (by decide) hh
  rw [mul_val] at hu
  unfold Encloses sub P
  push_cast at hl hu ⊢
  rw [le_div_iff₀ pos_unit,div_le_iff₀ pos_unit]
  norm_num [unit] at hl hu ⊢
  constructor <;> linarith

def lowI (x : ℚ) (l : ℕ) := ((shapeA (point x)).mul (sub l)).sub (point (1/5000))
def highI (x : ℚ) (l : ℕ) := ((shapeA (point x)).mul (sub l)).add (point (1/5000))

theorem atWalls {i : ℕ} (hx : (x:ℝ) ∈ Icc (1/1000) Real.pi)
    (hz : checkZ x j = true) (hl : checkP box8.low j l = true)
    (hu : checkP box8.high j i = true) :
    (lowI x l).Encloses (bot 8 x) ∧ (highI x i).Encloses (top 8 x) := by
  have hd : (x:ℝ) ∈ Icc 0 Real.pi := ⟨by linarith [hx.1],hx.2⟩
  have hc : cut box8 = 1/1000 := by
    rw [cut,show box8.divisor=1000 by rfl]
    norm_num
  have he : (point (1/5000)).Encloses (bump box8 x) := by
    rw [bump,hc,min_eq_right hx.1,show (1:ℝ)/1000/5 = ↑(1/5000:ℚ) by norm_num]
    exact encloses_point _
  change (lowI x l).Encloses (L box8 x) ∧ (highI x i).Encloses (U box8 x)
  rw [evalL _ hd,evalU _ hd]
  exact ⟨encloses_sub (encloses_mul (atA x) (atP hl (atZ hz))) he,
    encloses_add (encloses_mul (atA x) (atP hu (atZ hz))) he⟩

theorem atB {t z : ℝ} {out : RatInterval} (ht : a.Encloses t) (hz : b.Encloses z)
    (h : checkB a b out = true) : out.Encloses (beta 8 t z) := by
  simp only [checkB,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h1,h2,h3⟩,he⟩ := h
  have hr : ((point (1/4)).mul b).Encloses (rate 8*z) :=
    encloses_mul (by convert encloses_point (1/4) using 1; norm_num [rate]) hz
  have h0 : (0:ℝ) < rate 8*z := lt_of_lt_of_le (by exact_mod_cast h1) hr.1
  have hp := pos_of_mul_pos_right h0 (rate_pos (by decide : 1 ≤ 8)).le
  rw [beta,Qb_of_pos hp]
  exact cast (encloses_mul ht (encloses_div h1 (encloses_sub one
    (expGrid_sound _ _ (encloses_neg hr) h2 h3)) hr)) he

end VortexM2.Cell.Eval
