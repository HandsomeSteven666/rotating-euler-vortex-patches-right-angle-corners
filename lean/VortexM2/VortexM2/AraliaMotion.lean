import VortexM2.AraliaAnchor

open Filter Set
namespace VortexM2.Aralia
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Acacia (Pair atY row)
open Tamarix (column theta)
open Sorbus (site)
variable {v : Pair} {l₀ : ℤ} {w u : ℕ}

theorem precise (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |site y/m-theta m y| ≤ 1/2^83 := by
  have ht := Tamarix.aligned hp.order
  simp only [Tamarix.validAt,Bool.and_eq_true] at ht
  have hv := Tamarix.checked ht.2 hy
  have he := (Tamarix.fit hp (Tamarix.outer_mem hy)).angle
  rw [Tamarix.outer_eq]
  exact (abs_sub_le _ _ _).trans ((add_le_add he hv).trans (by norm_num))

def value (m : ℕ) (l : ℤ) (y : ℝ) := (l:ℝ)*(site y/m)
def raw (m : ℕ) (l : ℤ) (y : ℝ) := polarUnit (value m l y)
def undo (m : ℕ) (l : ℤ) (y : ℝ) := polarUnit (-value m l y)
def normalized (m : ℕ) (l : ℤ) (v : Pair) (y : ℝ) := undo m l y*v.val y

theorem undo_eq (m : ℕ) (l : ℤ) (y : ℝ) (q : Pair) :
    ‖q.val y-raw m l y‖ = ‖normalized m l q y-1‖ := by
  have he : undo m l y*raw m l y = 1 := by
    rw [undo,raw,← polarUnit_add,neg_add_cancel]
    apply Complex.ext <;> simp [polarUnit]
  rw [normalized,← he,← mul_sub,norm_mul,undo,polarUnit_norm,one_mul]

theorem undo_deriv (m : ℕ) (l : ℤ) (y : ℝ) :
    HasDerivAt (undo m l) (undo m l y*I*↑(5*value m l y:ℝ)) y := by
  have he : HasDerivAt Tamarix.outer 5 y := by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul 5).const_add 14)
  have hs : HasDerivAt site (-site y*5) y := by
    rw [show site = Grove.angle ∘ Tamarix.outer from funext Tamarix.outer_eq]
    exact (Stem.angle_deriv _).comp y he
  have hv : HasDerivAt (fun t => -value m l t) (5*value m l y) y := by
    convert ((hs.div_const (m:ℝ)).const_mul (l:ℝ)).neg using 1
    unfold value
    ring
  have h := (hv.ofReal_comp.mul_const I).cexp
  rw [show undo m l = fun t => Complex.exp (((-value m l t:ℝ):ℂ)*I) from
    funext (fun _ => Stem.polar_exp _)]
  convert h using 1
  ring

def rateV (m : ℕ) (l : ℤ) (v : Pair) (y : ℝ) :=
  speedV v y+I*↑(5*value m l y:ℝ)*v.val y

theorem norm_deriv (m : ℕ) (l : ℤ) (v : Pair) (y : ℝ) :
    HasDerivAt (normalized m l v) (undo m l y*rateV m l v y) y := by
  convert (undo_deriv m l y).mul (vector_deriv v y) using 1
  unfold rateV
  ring

theorem tangent_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hl : |(l₀:ℝ)| ≤ 192) (hc : validRot m l₀ v = true) :
    ‖undo m l₀ y*rateV m l₀ v y‖ ≤ 1/2^71 := by
  have h := bounded_unit hc hy
  simp only [validRot,Bool.and_eq_true] at hc
  have he := rate_ok hc.1.1 hy
  rw [norm_mul,undo,polarUnit_norm,one_mul,rateV]
  refine (Willow.norm_le_norm_sub_add _ _).trans ((add_le_add le_rfl he).trans ?_)
  rw [add_sub_add_left_eq_sub,← sub_mul,← mul_sub,← Complex.ofReal_sub,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,value,← mul_assoc,← mul_sub,abs_mul,abs_mul]
  have hn : |(5:ℝ)| * |(l₀:ℝ)| ≤ 5*192 :=
    mul_le_mul (by norm_num) hl (abs_nonneg _) (by norm_num)
  have hb := mul_le_mul hn (precise hp hy) (abs_nonneg _) (by norm_num)
  exact (add_le_add (mul_le_mul hb h (norm_nonneg _) (by norm_num)) le_rfl).trans (by norm_num)

end
end VortexM2.Aralia
