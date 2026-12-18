import VortexM2.AcaciaModels

open Filter Set
namespace VortexM2.Acacia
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

open Sorbus (site)
open Fir (origin target Near)
open Yew (Ratio stable)
def fixed (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  major m 0 F (site y) (1/2)

theorem fixed_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    2*fixed m F y = Maple.vector m F (site y*(1/2)) := by
  rw [fixed,major,Ash.foot,if_pos rfl]
  push_cast
  ring

theorem base_near (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (major m 0 F (site y) (1/2)) origin := by
  refine ⟨?_,?_,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · have h := norm_sub_le_norm_sub_add_norm_sub
      (Maple.vector m F (site y*(1/2))) (low m y) (Aspen.linear 1)
    have ha := (h.trans (add_le_add (small hp hy).gap (low_bound hp.order hy)))
    rw [← fixed_eq,show Aspen.linear 1 = 2*origin by rw [origin];ring,
      ← mul_sub,norm_mul,Complex.norm_ofNat] at ha
    exact (le_of_mul_le_mul_left (ha.trans (by norm_num : _ ≤ (2:ℝ)*(1/8))) (by norm_num))
  all_goals norm_num [origin,Aspen.linear,Complex.div_ofNat_im,Complex.div_ofNat_re,abs_div]

theorem side_gap (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖2*(fixed m F y+shift m F (site y) p)-(low m y+2*turn m p y)‖ ≤ 1/2^68 := by
  rw [mul_add,fixed_eq,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [(small hp hy).gap,(direction hp hy p).gap]

theorem shifted_near (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Near (major m 0 F (site y) (1/2)+shift m F (site y) p) (target p) := by
  refine ⟨?_,?_,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (side_gap hp hy p) (shifted_bound hp.order hy p))
    rw [← mul_sub,norm_mul,Complex.norm_ofNat] at h
    exact le_of_mul_le_mul_left (h.trans (by norm_num : _ ≤ (2:ℝ)*(1/8))) (by norm_num)
  all_goals cases p <;> norm_num [origin,Aspen.linear,target,Maple.pick,
    Complex.div_ofNat_im,Complex.div_ofNat_re,abs_div]

theorem center (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Ratio ((fixed m F y-Fir.origin)/Fir.origin) (2*Fir.origin)
      (low m y-2*Fir.origin) := by
  apply stable (base_near hp hy)
  rw [← fixed,fixed_eq]
  exact (small hp hy).gap.trans (by norm_num)

theorem side (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Ratio ((fixed m F y+shift m F (site y) p-Fir.target p)/Fir.target p)
      (2*Fir.target p) (low m y+2*turn m p y-2*Fir.target p) := by
  exact stable (shifted_near hp hy p) (side_gap hp hy p)

def upper (m : ℕ) (F : ℝ → ℝ) (y : ℝ) := major m 0 F (site y) 96

theorem upper_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    upper m F y = 96*Maple.vector m F (site y*96) := by
  rw [upper,major,Ash.foot,if_pos rfl]
  push_cast
  rfl

theorem bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    96 ≤ ‖96*high m y‖ ∧ ‖96*high m y-upper m F y‖ ≤ 96/2^74 ∧ 95 ≤ ‖upper m F y‖ := by
  have ha : 96 ≤ ‖96*high m y‖ := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [(size hp.order hy).1]
  have hb : ‖96*high m y-upper m F y‖ ≤ 96/2^74 := by
    rw [upper_eq,← mul_sub,norm_mul,Complex.norm_ofNat,norm_sub_rev]
    linarith only [(large hp hy).gap]
  exact ⟨ha,hb,by linarith only [Willow.norm_le_norm_sub_add (96*high m y) (upper m F y),ha,hb]⟩

theorem endRatio (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Ratio (shift m F (site y) p/upper m F y) (96*high m y) (turn m p y) := by
  obtain ⟨ha,hb,hc⟩ := bound hp hy
  have hn : upper m F y ≠ 0 := norm_pos_iff.mp (by linarith only [hc])
  have hh := direction hp hy p
  have hs : ‖shift m F (site y) p/upper m F y‖ ≤ 1/2 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [hh.exact,hc]
  refine ⟨hs,by linarith only [ha],?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (shift m F (site y) p) _).trans ?_
  have he (Z : ℂ) : 96*high m y*(Z/upper m F y)-Z =
      (96*high m y-upper m F y)*(Z/upper m F y) := by
    rw [sub_mul,mul_div_cancel₀ _ hn]
  rw [he,norm_mul]
  exact (add_le_add (mul_le_mul hb hs (norm_nonneg _) (by norm_num)) hh.gap).trans
    (by norm_num)

end
end VortexM2.Acacia
