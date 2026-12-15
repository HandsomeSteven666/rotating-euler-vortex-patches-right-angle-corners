import VortexM2.HolPlane
import VortexM2.RootError

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid

def param (x : ℝ) := (x+1)/254

def column (A : Poly) (u : ℝ) (T : ℂ) :=
  plane u (Disk.q A ((T+1)/254)) (Disk.sample A u ((T+1)/254))

theorem pull (A : Poly) (u : ℝ) :
    joukowskiPull (column A u) = fun T =>
      plane u (Disk.q A (Disk.chart T)) (Disk.sample A u (Disk.chart T)) := by
  have he (T : ℂ) : ((T+T⁻¹)/2+1)/254 = Disk.chart T := by
    rw [Disk.chart,panelJoukowski]
    push_cast
    ring
  ext1 T
  rw [joukowskiPull,column,he]

theorem column_holo (ht : Disk.audit A = true) (hu : Regular u) :
    AnalyticOnNhd ℂ (joukowskiPull (column A u)) unitAnnulus := by
  rw [pull]
  obtain ⟨hp,hq,_⟩ := Disk.analytic ht u hu.mem hu.ne
  exact fun T hT => plane_holo (f:=fun t => Disk.q A (Disk.chart t))
    (g:=fun t => Disk.sample A u (Disk.chart t)) (hp T hT) (hq T hT)
    (inputs hu ht (Disk.ellipse hT))

theorem column_bound (ht : Disk.audit A = true) (hu : Regular u) :
    ∀ T ∈ unitAnnulus, ‖joukowskiPull (column A u) T‖ ≤ 3000*R := by
  rw [pull]
  exact fun _ hT => plane_le (inputs hu ht (Disk.ellipse hT))

def source (A : Poly) := centerPolynomial (Density.decode A)
def field (A : Poly) (x : ℝ) := Primitive.sectionAt (source A) (param x)

theorem column_real (A : Poly) (u x : ℝ) : column A u x = (field A x u:ℂ) := by
  have he : ((x:ℂ)+1)/254 = (param x:ℂ) := by simp [param]
  rw [column,he,Disk.q_real,Disk.sample_real,plane_real]
  rfl

theorem column_error {n : ℕ} (ht : Disk.audit A = true) (hu : Regular u) (hn : 0 < n)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    |field A x u - interp n (fun y => field A y u) x| ≤ 8*(3000*R)/2^n := by
  simpa only [column_real,Complex.ofReal_re] using
    analytic_error (column_holo ht hu) (column_bound ht hu) hn hx

end
end VortexM2.Hol
