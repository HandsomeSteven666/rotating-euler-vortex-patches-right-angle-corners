import VortexM2.ScaleExpAngles

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (noise)
open GlobalQ (tol tp Close)
variable {P F : ℝ → ℝ} {A : Wall.Poly}

def radial (A : Wall.Poly) (m n : ℕ) := radius (input A m n)
def horizontal (m n k : ℕ) := cosine (rootIndex m n k)
def vertical (m n k : ℕ) := sine (rootIndex m n k)

def Good (m : ℕ) (F : ℝ → ℝ) (A : Wall.Poly) (s : ℝ) (n : ℕ) :=
  Orbit.Values m F s (read (cosine n)) (read (radial A m n))
    (fun k => read (horizontal m n k)) (fun k => read (vertical m n k))

theorem supply (hs : s ∈ Icc Tail.cut Real.pi) (hn : Close s n)
    (hm : 2 ≤ m) (hu : m ≤ 3) (hg : Bridge.Frame P F y)
    (he : |mellinQ P (centerZ s) - GlobalQ.evaluate A (GlobalQ.index n)| ≤ 1/2^197) :
    Good m F A s n := by
  have hl := Orbit.range hs
  have ht := hg.cap s hl
  have hb : F s ∈ Icc (0:ℝ) 20 := ⟨ht.1,by linarith only [ht.2.2,hs.2,Real.pi_lt_four]⟩
  have hr := rad_cost hs (by omega : 1 ≤ m) hb (Orbit.raw_height hg hs hn he)
  have hp := phase_err hs hn
  have hx : (n:ℝ)/scale ≤ 32 := by
    linarith only [(abs_le.mp hp).1,hs.2,Real.pi_lt_four,GlobalQ.ts]
  have hv := trig hs hx (hp.trans ((by norm_num [GlobalQ.tol] :
    4*tol ≤ 1/2^206/2).trans (div_le_div_of_nonneg_right (Orbit.tiny hs) (by norm_num))))
  exact ⟨hs,⟨hm,hu⟩,ht.1,hr.1,hr.2,⟨hv.1,hv.2.2.1⟩,fun _ hk =>
    trig hs (roots_small hs hn hm hu hk) (angle_err hs hn hm hu hk)⟩

theorem two (hs : s ∈ Icc Tail.cut Real.pi) (hn : Close s n) :
    Good 2 initialNewtonProfile Density.a2 s n :=
  supply hs hn le_rfl (by decide) Bridge.frame2 (GlobalQ.center_values (Orbit.range hs) hn).1

theorem three (hs : s ∈ Icc Tail.cut Real.pi) (hn : Close s n) :
    Good 3 Solo.F Density.a3 s n :=
  supply hs hn (by decide) le_rfl Bridge.frame3 (GlobalQ.center_values (Orbit.range hs) hn).2

end
end VortexM2.ScaleExp
