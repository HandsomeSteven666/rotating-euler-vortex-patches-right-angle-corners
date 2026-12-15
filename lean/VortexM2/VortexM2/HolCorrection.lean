import VortexM2.HolScalar

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid

def plain (A H : Poly) (a b x : ℝ) := Density.code (source A) H a b (param x)

theorem plain_error (ht : Disk.audit A = true) (hh : short H)
    (ha : |a| ≤ 280) (hb : |b| ≤ 10^22) (hx : x ∈ Icc (-1:ℝ) 1) :
    |plain A H a b x - interp 176 (plain A H a b) x| ≤ residualCap := by
  let L := fun t : ℂ => scalar A H a b ((t+1)/254)
  have hp : joukowskiPull L = fun t => scalar A H a b (Disk.chart t) := by
    ext1 t
    rw [joukowskiPull]
    have he : ((t+t⁻¹)/2+1)/254 = Disk.chart t := by
      rw [Disk.chart,panelJoukowski]
      push_cast
      ring
    unfold L
    rw [he]
  have he : AnalyticOnNhd ℂ (joukowskiPull L) unitAnnulus := by
    rw [hp]
    exact fun t hT => (scalar_holo _ _ _ _ (Disk.ellipse hT)).comp (Disk.chart_holo hT)
  have hg : ∀ t ∈ unitAnnulus, ‖joukowskiPull L t‖ ≤ 10^23 := by
    rw [hp]
    exact fun t hT => scalar_le ht hh ha hb (Disk.ellipse hT)
  have hr : (fun y : ℝ => (L y).re) = plain A H a b := by
    ext1 y
    unfold L
    rw [show ((y:ℂ)+1)/254 = (param y:ℂ) by simp [param],scalar_real,Complex.ofReal_re]
    rfl
  have hv := analytic_error he hg (by decide : 0 < 176) hx
  rw [hr,show (L x).re = plain A H a b x from congrFun hr x] at hv
  exact hv.trans (by norm_num [residualCap])

def profile (A H : Poly) (a b x : ℝ) := localTerm A x + plain A H a b x

theorem profile_error {G : ℝ → ℝ} {Y : ℝ} (ht : Disk.audit A = true)
    (hg : Frame (source A) G Y) (hh : short H) (ha : |a| ≤ 280) (hb : |b| ≤ 10^22)
    (hx : x ∈ Ioc (-1:ℝ) 1) :
    |profile A H a b x - interp 176 (profile A H a b) x| ≤ 3*residualCap := by
  rw [show profile A H a b = fun y => localTerm A y + plain A H a b y from rfl,
    add_rule,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (local_176 ht hg hx)
    (plain_error ht hh ha hb (Ioc_subset_Icc_self hx))).trans_eq (by ring))

end
end VortexM2.Hol
