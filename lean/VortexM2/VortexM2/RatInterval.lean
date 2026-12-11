import VortexM2.RationalHyperbolicTaylor
import Mathlib.Data.Real.Pi.Bounds

namespace VortexM2
structure RatInterval where
  lo : ℚ
  hi : ℚ
  deriving Repr

namespace RatInterval

def Encloses (a : RatInterval) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)

def point (q : ℚ) : RatInterval := ⟨q,q⟩
def add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : RatInterval) : RatInterval := ⟨-a.hi,-a.lo⟩
def sub (a b : RatInterval) : RatInterval := a.add b.neg
def widen (a : RatInterval) (e : ℚ) : RatInterval := ⟨a.lo-e,a.hi+e⟩
def mul (a b : RatInterval) : RatInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def inv (a : RatInterval) : RatInterval := ⟨a.hi⁻¹,a.lo⁻¹⟩
def div (a b : RatInterval) : RatInterval := a.mul b.inv

theorem encloses_point (q : ℚ) : (point q).Encloses (q:ℝ) := ⟨le_rfl,le_rfl⟩

theorem encloses_add {a b : RatInterval} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (a.add b).Encloses (x+y) := by
  unfold Encloses add
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem encloses_neg {a : RatInterval} {x : ℝ} (hx : a.Encloses x) :
    a.neg.Encloses (-x) := by
  unfold Encloses neg
  push_cast
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem encloses_sub {a b : RatInterval} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (a.sub b).Encloses (x-y) := by
  simpa only [sub,sub_eq_add_neg] using encloses_add hx (encloses_neg hy)

theorem linear_between {l h x v L U : ℝ} (hl : l≤x) (hu : x≤h)
    (h₁ : L≤l*v) (h₂ : L≤h*v) (h₃ : l*v≤U) (h₄ : h*v≤U) :
    L≤x*v ∧ x*v≤U := by
  rcases le_total 0 v with hv | hv
  · exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hl hv),(mul_le_mul_of_nonneg_right hu hv).trans h₄⟩
  · exact ⟨h₂.trans (mul_le_mul_of_nonpos_right hu hv),(mul_le_mul_of_nonpos_right hl hv).trans h₃⟩

theorem encloses_mul {a b : RatInterval} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) :
    (a.mul b).Encloses (x*y) := by
  let L := ((a.mul b).lo:ℝ)
  let U := ((a.mul b).hi:ℝ)
  have hL : L=min (min ((a.lo:ℝ)*b.lo) ((a.lo:ℝ)*b.hi)) (min ((a.hi:ℝ)*b.lo) ((a.hi:ℝ)*b.hi)) := by
    unfold L mul
    push_cast
    rfl
  have hU : U=max (max ((a.lo:ℝ)*b.lo) ((a.lo:ℝ)*b.hi)) (max ((a.hi:ℝ)*b.lo) ((a.hi:ℝ)*b.hi)) := by
    unfold U mul
    push_cast
    rfl
  have hlby := linear_between (L:=L) (U:=U) (v:=(a.lo:ℝ)) hy.1 hy.2
    (by rw [mul_comm (b.lo:ℝ) (a.lo:ℝ),hL]; exact (min_le_left _ _).trans (min_le_left _ _))
    (by rw [mul_comm (b.hi:ℝ) (a.lo:ℝ),hL]; exact (min_le_left _ _).trans (min_le_right _ _))
    (by rw [mul_comm (b.lo:ℝ) (a.lo:ℝ),hU]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [mul_comm (b.hi:ℝ) (a.lo:ℝ),hU]; exact (le_max_right _ _).trans (le_max_left _ _))
  have hhby := linear_between (L:=L) (U:=U) (v:=(a.hi:ℝ)) hy.1 hy.2
    (by rw [mul_comm (b.lo:ℝ) (a.hi:ℝ),hL]; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [mul_comm (b.hi:ℝ) (a.hi:ℝ),hL]; exact (min_le_right _ _).trans (min_le_right _ _))
    (by rw [mul_comm (b.lo:ℝ) (a.hi:ℝ),hU]; exact (le_max_left _ _).trans (le_max_right _ _))
    (by rw [mul_comm (b.hi:ℝ) (a.hi:ℝ),hU]; exact (le_max_right _ _).trans (le_max_right _ _))
  rw [mul_comm] at hlby hhby
  exact linear_between hx.1 hx.2 hlby.1 hhby.1 hlby.2 hhby.2

theorem encloses_inv {a : RatInterval} {x : ℝ} (hp : 0<a.lo) (hx : a.Encloses x) :
    a.inv.Encloses x⁻¹ := by
  have ha : 0<(a.lo:ℝ) := by exact_mod_cast hp
  unfold Encloses inv
  push_cast
  exact ⟨inv_anti₀ (ha.trans_le hx.1) hx.2,inv_anti₀ ha hx.1⟩

theorem encloses_div {a b : RatInterval} {x y : ℝ} (hp : 0<b.lo)
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.div b).Encloses (x/y) := by
  simpa only [div,div_eq_mul_inv] using encloses_mul hx (encloses_inv hp hy)

theorem encloses_widen {a : RatInterval} {x y : ℝ} {e : ℚ} (hx : a.Encloses x)
    (he : |y-x|≤(e:ℝ)) : (a.widen e).Encloses y := by
  unfold Encloses widen
  push_cast
  exact ⟨by linarith [hx.1,(abs_le.mp he).1],by linarith [hx.2,(abs_le.mp he).2]⟩

def pi : RatInterval := ⟨314159265358979323846/10^20,314159265358979323847/10^20⟩

theorem encloses_pi : pi.Encloses Real.pi := by
  unfold Encloses pi
  push_cast
  constructor
  · convert Real.pi_gt_d20.le using 1; norm_num
  · convert Real.pi_lt_d20.le using 1; norm_num

#print axioms encloses_mul
#print axioms encloses_pi
end RatInterval
end VortexM2
