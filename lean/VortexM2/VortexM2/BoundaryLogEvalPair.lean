import VortexM2.BoundaryLogTransfer

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {J : ℂ → ℂ}

def evalPair (J : ℂ → ℂ) (u c : ℂ) (r : ℝ) :=
  (evalPiece J u c r+evalPiece J (conj u) c r).re

theorem evalPair_error (hj : LogApprox J) (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (he : 1/2^300 ≤ d/2^100) (hs : Retained d s) (k : ℕ) :
    let u := mfoldPolarPoint m d (F d)
    let c := polarUnit (Orbit.angle m k s)
    let r := rad m (F s)
    |evalPair J u c r-nearPair u c r| ≤ 2^108 * unitError := by
  have ht := (hf.cap d hd).1
  have hu := motion_le m d ht
  have hv : ‖1-mfoldPolarPoint m d (F d)‖ ≤ 6*d :=
    (step_le m hd.1.le ht (hf.cap d hd).2.2).trans
      (div_le_self (by have := hd.1;positivity) (by exact_mod_cast (show 1 ≤ m by have := hm.1;omega)))
  have hu' : ‖conj (mfoldPolarPoint m d (F d))‖ ≤ 1 := by rwa [Complex.norm_conj]
  have hv' : ‖1-conj (mfoldPolarPoint m d (F d))‖ ≤ 6*d := by
    rwa [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
  have hr : rad m (F s) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans (radius m (hf.cap s hs.phase).1)⟩
  obtain ⟨hz,hw,hx⟩ := clearance hm hf hd hs k
  dsimp only [evalPair,nearPair]
  rw [← Complex.sub_re,add_sub_add_comm]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact (add_le_add (evalPiece_error hj hr (polarUnit_norm _) hu hv he hz hw)
    (evalPiece_error hj hr (polarUnit_norm _) hu' hv' he hz hx)).trans_eq (by ring)

end
end VortexM2.BoundaryLog
