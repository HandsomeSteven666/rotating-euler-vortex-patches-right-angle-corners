import VortexM2.AshZero

open Filter Set
namespace VortexM2.Lime
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem cone (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) : F s ≤ 2*s := by
  have ha : Atlas.test (Bud.raw m) = true := by
    rw [Bud.raw]
    split
    · exact Atlas.test2
    · exact Atlas.test3
  have hh := (Atlas.control ha _ (Bridge.zmem hs)
    (centerZ s) (by norm_num)).1
  rw [Disk.q_real,Complex.norm_real,Real.norm_eq_abs] at hh
  have hu : |mellinQ (Sepal.source m) (centerZ s)| ≤ 2 := by
    rw [← Bud.raw_source]
    exact hh
  have hx : |1-s/(2*Real.pi)| ≤ 1 := by
    have hn : s/(2*Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith only [hs.2,Real.pi_pos])
    rw [abs_of_nonneg (sub_nonneg.mpr hn)]
    exact sub_le_self _ (div_nonneg hs.1.le (by positivity))
  have he := mul_le_mul hx hu (abs_nonneg _) zero_le_one
  rw [hp.graph.frame.graph _ hs,centerA,mul_assoc,mul_comm 2 s]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  rw [← abs_mul,one_mul] at he
  exact (le_abs_self _).trans he

theorem step (m : ℕ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t ≤ 2*d) :
    ‖1-mfoldPolarPoint m d t‖ ≤ 3*d/m := by
  have hg : ‖1-polarUnit (d/m)‖ ≤ d/m := by
    apply le_of_sq_le_sq _ (div_nonneg hd (Nat.cast_nonneg _))
    rw [BoundaryLog.chord]
    linarith only [one_sub_cos_le_quad (d/m)]
  have hh : ‖(1:ℂ)-(rad m t:ℂ)‖ ≤ t/m := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Primitive.rad,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg ht (Nat.cast_nonneg _)))))]
    linarith only [Real.add_one_le_exp (-(t/m))]
  have he := dist_triangle (1:ℂ) (polarUnit (d/m)) (mfoldPolarPoint m d t)
  simp only [dist_eq_norm_sub] at he
  refine he.trans ?_
  rw [show polarUnit (d/m)-mfoldPolarPoint m d t =
      (1-(rad m t:ℂ))*polarUnit (d/m) by rw [sub_mul,one_mul];rfl,
    norm_mul,polarUnit_norm,mul_one]
  refine (add_le_add hg hh).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (Nat.cast_nonneg _)

theorem near (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (p : Bool) :
    ‖1-vertex m F d p‖ ≤ 3*(d/m) := by
  have ht := step m hd.1.le (hp.graph.frame.cap d hd).1 (cone hp hd)
  rw [mul_div_assoc] at ht
  cases p
  · exact ht
  · change ‖1-conj _‖ ≤ _
    rwa [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]

theorem vertex_norm (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (p : Bool) :
    ‖vertex m F d p‖ ≤ 1 := by
  have he : ‖mfoldPolarPoint m d (F d)‖ ≤ 1 := by
    rw [mfoldPolarPoint,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact BoundaryLog.radius m (hp.graph.frame.cap d hd).1
  cases p
  · exact he
  · change ‖conj _‖ ≤ _
    rwa [Complex.norm_conj]

end
end VortexM2.Lime
