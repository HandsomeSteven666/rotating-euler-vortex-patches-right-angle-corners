import VortexM2.CanopyExchange

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open RootGrid PanelTrace

def payload (F : ℝ → ℝ) (d x : ℝ) := Tangent.localValue x (F (x*d)/d) (F d/d)
def samples (F : ℝ → ℝ) (w : ℝ) := stencil (payload F (Limit.angle (locate 78 50 w)))
def compressed (F : ℝ → ℝ) (L : ℝ) := interp 112 (samples F) (parameter L)

theorem small_angle (hl : 78 ≤ L) : Limit.angle L ≤ 1/3072 :=
  (Tangent.after_78 hl).trans (by norm_num)

theorem payload_eq (hg : Frame (Hol.source A) F M) (hx : Range x) (hl : 78 ≤ L) :
    trace A x L = payload F (Limit.angle L) x := by
  have he : 1 ≤ L := by linarith only [hl]
  have hp := (Limit.angle_phase he).1
  have hu : x*Limit.angle L ≤ Real.pi :=
    (mul_le_mul hx.2 (small_angle hl) hp.le (by norm_num)).trans
      (by linarith only [Real.pi_gt_three])
  exact total_real hg hx he ⟨mul_pos hx.1 hp,hu⟩

theorem samples_eq (hg : Frame (Hol.source A) F M) (hw : w ∈ Icc (-1:ℝ) 1) :
    stencil (fun x => table A x w) = samples F w := by
  have he := (locate_range (a:=78) (by norm_num : (0:ℝ) ≤ 50) hw).1
  unfold samples
  have hv := stencil_change (F:=fun x => table A x w) (G:=payload F (Limit.angle (locate 78 50 w)))
    (le_rfl : (0:ℝ) ≤ 0) (fun x hx => by
      change |trace A x (locate 78 50 w)-payload F (Limit.angle (locate 78 50 w)) x| ≤ 0
      rw [payload_eq hg hx.range he,sub_self,abs_zero])
  rw [mul_zero] at hv
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hv)

theorem table_error (ht : Disk.audit A = true) (hg : Frame (Hol.source A) F M)
    (hl : L ∈ Icc (78:ℝ) 128) :
    |stencil (payload F (Limit.angle L))-compressed F L| ≤ 96*(1/2^87) := by
  have he := stencil_change (F:=payload F (Limit.angle L))
    (G:=fun x => interp 112 (table A x) (parameter L))
    (by norm_num : (0:ℝ) ≤ 1/2^87) (fun x hx => by
      rw [← payload_eq hg hx.range hl.1]
      exact point_error ht hx hl)
  rw [exchange (table A)] at he
  have hv : interp 112 (fun w => stencil (fun x => table A x w)) (parameter L) = compressed F L := by
    rw [compressed,Hol.weights,Hol.weights]
    exact Finset.sum_congr rfl fun j _ => by rw [samples_eq hg (node_mem 112 j)]
  rwa [hv] at he

theorem scaled_sum (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/3072) (F : ℝ → ℝ) :
    (Reach.narrow hd).eval (Tangent.planar F d) = stencil (payload F d) := by
  have hf : Tangent.planar F d = fun s => payload F d (s/d)/d := by
    funext s
    rw [Tangent.planar,payload,div_mul_cancel₀ _ hd.1.ne']
  rw [hf,Grids.eval,aligned_eval hd.1 (align_first hd),aligned_eval hd.1 (align_second hd hl),
    stencil]

end
end VortexM2.Canopy
