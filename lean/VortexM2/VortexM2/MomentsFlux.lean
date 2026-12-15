import VortexM2.MomentsRule

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

def layer (m : ℕ) (G : ℝ → ℝ) (ξ s : ℝ) := G s*Tail.mass m s (ξ*G s)
def area (m : ℕ) (G : ℝ → ℝ) (s : ℝ) := Primitive.fluxCol m s (G s)
def edge (m : ℕ) (G : ℝ → ℝ) (s : ℝ) := Tail.edge m s (G s)

theorem area_eq (hm : 2 ≤ m) (G : ℝ → ℝ) (hs : s ∈ Ioc 0 Real.pi) :
    (∫ ξ in (0:ℝ)..1, layer m G ξ s) = area m G s := by
  have hh := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1)
    (Tail.mass m s) (G s)
  rw [smul_eq_mul,zero_mul,one_mul] at hh
  have he : Real.cos s < 1 := lt_of_le_of_ne (Real.cos_le_one _)
    (fun e => hs.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith only [hs.1,Real.pi_pos] : -(2*Real.pi) < s)
      (by linarith only [hs.2,Real.pi_pos] : s < 2*Real.pi)).mp e))
  unfold layer area
  rw [intervalIntegral.integral_const_mul,hh,← Primitive.flux_col (by omega : 1 ≤ m) he,Tail.base]

theorem layer_cell (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (p : Panel a h) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    Cell (layer m G ξ) a h 10000 :=
  cell (f:=Atlas.flux m A ξ) p (fun _ hz => Atlas.flux_bound ht hg hm hz hξ)
    (fun _ hs => Atlas.flux_real hg hs m ξ)

theorem edge_cell (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (p : Panel a h) : Cell (edge m G) a h (4500/mid a h) :=
  cell (f:=Atlas.edge m A) p (fun _ hz => Atlas.edge_bound ht hg hm hz)
    (fun _ hs => Atlas.edge_real hg hs m)

end
end VortexM2.Moments
