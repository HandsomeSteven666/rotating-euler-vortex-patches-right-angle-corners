import VortexM2.LimeResponse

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

theorem ray_bound (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) : |Clover.ray m F d x| ≤ 7596 := by
  have he (k : ℕ) : |Clover.pieceAt m F d k x| ≤ 2532 := by
    change |(Clover.branch m k F d (vertex m F d false) x+
      Clover.branch m k F d (vertex m F d true) x).re| ≤ _
    exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
      ((add_le_add (bound hp hd hx k false) (bound hp hd hx k true)).trans (by norm_num)))
  change |∑ k ∈ Finset.range m, Clover.pieceAt m F d k x| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun k _ => he k)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hm : (m:ℝ) ≤ 3 := by exact_mod_cast hp.order.2
  linarith only [hm]

def start : ℝ := 1/2^56
theorem begins : Clover.floor ≤ start := by norm_num [Clover.floor,start]
theorem before (hd : d ∈ Ioc 0 Real.pi) : start ≤ Clover.ceiling d :=
  le_trans (by norm_num [start] : start ≤ 1) (Clover.height hd)

theorem first_interval (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) :
    Clover.Track (Clover.ray m F d) Clover.floor start 0 (11/10^14) := by
  have he : Clover.Track (Clover.ray m F d) Clover.floor start (0-0)
      (7596*(start-Clover.floor)) := by
    apply Clover.Track.step (fun _ => 0) begins
    intro x hx
    refine ⟨0,hasDerivAt_const x 0,?_⟩
    rw [sub_zero]
    exact ray_bound hp hd (Icc_subset_Icc le_rfl (before hd) hx)
  exact he.round (by norm_num [start,Clover.floor])

theorem prefix2 (hd : d ∈ Ioc 0 Real.pi) :
    Clover.Track (Clover.ray 2 initialNewtonProfile d) Clover.floor start 0 (11/10^14) :=
  first_interval Aspen.two hd

theorem prefix3 (hd : d ∈ Ioc 0 Real.pi) :
    Clover.Track (Clover.ray 3 Solo.F d) Clover.floor start 0 (11/10^14) :=
  first_interval Aspen.three hd

def Core (m : ℕ) (F : ℝ → ℝ) :=
  ∀ i < 10, ∀ x ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i x)
    Clover.Track (Clover.ray m F d) start (Clover.ceiling d) (table m i x) (79/10^14)

theorem direct (hp : Profile m F M) (hc : Core m F) : Clover.Direct m F := by
  intro i hi x hx
  have hd := Limit.angle_phase (PanelTrace.locate_mem Graded.windows hi hx).1
  exact (Clover.Track.join begins (before hd) (first_interval hp hd) (hc i hi x hx)).round
    (by norm_num)

end
end VortexM2.Lime
