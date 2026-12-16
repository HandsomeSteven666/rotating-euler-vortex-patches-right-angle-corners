import VortexM2.PanelTraceModel

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open RootGrid
variable {B η δ ε : ℝ} {α : ℤ} {p : List ℤ}

/-- A short polynomial can be tested node by node, without evaluating a dense DCT. -/
def Fit (n : ℕ) (P : ℝ → ℝ) (ε δ : ℝ) : Prop :=
  ∃ p : List ℤ, p.length ≤ n ∧ (Density.mass p:ℝ) ≤ ε*10^19 ∧
    ∀ j < n, |P (node n j)-polynomial 0 p (node n j)| ≤ δ

theorem fit_bound (he : TracePanel.Extension unitAnnulus B F)
    (hn : n ∈ Ioc 0 512) (hd : 0 ≤ δ) (hc : Fit n P ε δ)
    (h : ∀ i < n, |F (node n i)-P (node n i)| ≤ noise)
    (hs : ε + 32*(noise+δ) + 8*B/2^n ≤ η) (hx : x ∈ Icc (-1:ℝ) 1) :
    |F x| ≤ η := by
  obtain ⟨p,hp,hm,hv⟩ := hc
  obtain ⟨f,ha,hb,hf⟩ := he
  have hu := analytic_error ha hb hn.1 hx
  rw [hf x hx,TracePanel.interp_match hf] at hu
  have hi : interp n F x - polynomial 0 p x = interp n (fun y => F y-polynomial 0 p y) x := by
    conv => lhs;rhs;rw [← poly_exact (n:=n) (by simpa only [zero_add] using hp)]
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  have hj (j : ℕ) (hj : j < n) :
      |F (node n j)-polynomial 0 p (node n j)| ≤ noise+δ :=
    (abs_sub_le _ (P (node n j)) _).trans (add_le_add (h j hj) (hv j hj))
  have hv1 : |interp n F x-polynomial 0 p x| ≤ 32*(noise+δ) := by
    rw [hi]
    have hh : (n:ℝ) ≤ 512 := by exact_mod_cast hn.2
    apply le_of_sq_le_sq _ (by unfold noise;positivity)
    exact (Hol.interpolation_bound hn.1 hx (F:=fun y => F y-polynomial 0 p y) hj).trans
      (by linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (noise+δ))])
  have hv2 := (poly_le p hx 0).trans ((div_le_iff₀ (by positivity : (0:ℝ)<10^19)).mpr hm)
  linarith only [hv2,hs,(abs_sub_abs_le_abs_sub _ _).trans hu,(abs_sub_abs_le_abs_sub _ _).trans hv1]

end
end VortexM2.PanelTrace
