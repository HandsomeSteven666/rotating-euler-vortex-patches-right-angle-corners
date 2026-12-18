import VortexM2.AcaciaCenter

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

open Sorbus (site window)
open Fir (one correction charge output)
open Catalpa (join_paths)
variable {l r₀ w v : Packet} {ε δ s₀ : ℝ}

theorem one_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : Fir.charge m F (site y) l r₀) (p : Bool) :
    ‖Ash.traceAt m 0 F (site y) (1/2) p (Oak.packet l 0 p)-
      Ash.traceAt m 0 F (site y) (1/2) p (Oak.packet r₀ 0 p)-Fir.one m F (site y) l r₀ p‖ ≤ 16/2^62 := by
  rw [Ash.traceAt,Ash.traceAt,Ash.end_eq hp.order.1 (window hy).1 (by norm_num : (0:ℝ) < 1/2),
    Ash.end_eq hp.order.1 (window hy).1 (by norm_num : (0:ℝ) < 1/2),Ash.jump_eq]
  exact (estimate hp hy p _ _).trans (div_le_div_of_nonneg_right (hc p) (by norm_num))

theorem correction_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : Fir.charge m F (site y) l r₀) :
    |Oak.value m F l (site y) (1/2)-Oak.value m F r₀ (site y) (1/2)-correction m F (site y) l r₀| ≤ 1/2^57 := by
  rw [Oak.value,Oak.value,Elm.value,Elm.value,Ash.branch,Ash.branch,← Complex.sub_re,
    add_sub_add_comm,correction]
  exact (Elm.split_pair (one_bound hp hy hc false) (one_bound hp hy hc true)).trans
    (by norm_num)

theorem finish_at (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hl : Oak.Chain m F (site y) start (1/2) v l s (Oak.loss start (1/2) Oak.tolerance+ε))
    (hr : Oak.Chain m F (site y) (1/2) 96 r₀ w t (Oak.loss (1/2) 96 Oak.tolerance+δ))
    (ha : Elm.edge m F (Oak.packet v) (site y) start (12*start))
    (hb : Elm.edge m F (Oak.packet w) (site y) 96 (2^36))
    (hc : Fir.charge m F (site y) l r₀)
    (he : ε+δ+|output m F (site y) v l r₀ w s t-s₀| ≤ 19/10^14) :
    Track (main m F (site y)) start 96 s₀ (55/10^14) := by
  apply join_paths hp (window hy).full hl hr ha hb
  have hh := abs_sub_le (Oak.estimate m F (site y) v l r₀ w s t) (output m F (site y) v l r₀ w s t) s₀
  unfold output at he
  rw [Oak.estimate,output,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at hh
  rw [Oak.estimate]
  linarith only [he,hh,correction_bound hp hy hc]

end
end VortexM2.Acacia
