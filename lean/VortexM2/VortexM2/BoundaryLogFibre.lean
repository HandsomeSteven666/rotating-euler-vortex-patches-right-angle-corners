import VortexM2.BoundaryLogSheetBound

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def fibre (A : Wall.Poly) (m k : ℕ) (d t : ℝ) (Z : ℂ) :=
  let u := mfoldPolarPoint m d t
  sheet A m k u d t Z + sheet A m k (conj u) (-d) t Z

theorem fibre_bound (h : Lens d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (k : ℕ) :
    AnalyticAt ℂ (fibre A m k d (F d)) Z ∧ ‖fibre A m k d (F d) Z‖ ≤ 2^20 := by
  obtain ⟨hs,hn,hp⟩ := phase_room hd h.site
  have hy : F d ∈ Icc 0 Real.pi := ⟨(hg.cap d hd).1,Atlas.graph_pi ht hg hd⟩
  have hu := motion_le m d hy.1
  have hv : ‖conj (mfoldPolarPoint m d (F d))‖ ≤ 1 := by rwa [Complex.norm_conj]
  rw [sub_eq_add_neg] at hn
  obtain ⟨h1,h2⟩ := sheet_bound h ht hg hm ha hp hs hy k hu
  obtain ⟨h3,h4⟩ := sheet_bound h ht hg hm ha hn hs hy k hv
  exact ⟨h1.add h3,(norm_add_le _ _).trans ((add_le_add h2 h4).trans (by norm_num))⟩

theorem fibre_real (h : Lens d s x) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (hx : x ∈ Ioc 0 Real.pi) (k : ℕ) :
    (fibre A m k d (F d) x).re =
      nearPair (mfoldPolarPoint m d (F d)) (polarUnit (Orbit.angle m k x)) (rad m (F x)) := by
  obtain ⟨hs,hn,hp⟩ := phase_room hd h.site
  have hy : F d ∈ Icc 0 Real.pi := ⟨(hg.cap d hd).1,Atlas.graph_pi ht hg hd⟩
  have hs' : Away (room d s) (s+0) := by rwa [add_zero]
  rw [sub_eq_add_neg] at hn
  have h0 := (h.arg_safe ht hg hm ha hs' ⟨le_rfl,Real.pi_pos.le⟩ k).1
  have h1 := (h.arg_safe ht hg hm ha hp hy k).1
  have h2 := (h.arg_safe ht hg hm ha hn hy k).1
  have hr := reversed m k x d (F d)
  rw [sub_eq_add_neg] at hr
  simp only [fibre,nearPair,sheet_real hg hx h1 h0 (shifted m k x d (F d)),
    sheet_real hg hx h2 h0 hr]

end
end VortexM2.BoundaryLog
