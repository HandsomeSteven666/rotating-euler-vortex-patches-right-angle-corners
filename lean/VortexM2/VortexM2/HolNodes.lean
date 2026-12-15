import VortexM2.HolEnergy

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid
variable {G : ℝ → ℝ} {Y ε : ℝ}

theorem stable (hε : 0 ≤ ε) (hx : x ∈ Ioc (-1:ℝ) 1)
    (h : ∀ j < 176, |F (node 176 j)| ≤ 78*ε) :
    |interp 176 F x| ≤ 1482*ε := by
  have he := interpolation_bound (by decide : 0 < 176) (Ioc_subset_Icc_self hx) h
  apply le_of_sq_le_sq _ (by positivity)
  push_cast at he
  exact he.trans (by nlinarith only [sq_nonneg ε])

theorem uniform (ht : Disk.audit A = true) (hg : Frame (source A) G Y) (hh : short H)
    (ha : |a| ≤ 280) (hb : |b| ≤ 10^22) (hε : residualCap ≤ ε)
    (h : ∀ j < 176, |profile A H a b (node 176 j)| ≤ 78*ε) (hx : x ∈ Ioc (-1:ℝ) 1) :
    |profile A H a b x| ≤ 1499*ε := by
  have hp : 0 ≤ ε := le_trans (by norm_num [residualCap]) hε
  have he := (abs_add_le _ _).trans (add_le_add (profile_error ht hg hh ha hb hx)
    (stable hp hx h))
  rw [sub_add_cancel] at he
  linarith only [he,hε,hp]

def Nodes (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) :=
  ∀ j < 176, |Density.model m P G H (param (node 176 j))| ≤ 78*ε

theorem check (ht : Disk.audit A = true) (hg : Frame (source A) G Y) (hh : short H)
    (hm : 2 ≤ m) (hε : residualCap ≤ ε) (h : Nodes m (source A) G H ε) :
    Density.Check m (source A) G H ε := by
  have he (x : ℝ) (hx : x ∈ Ioc (-1:ℝ) 1) :
      Density.model m (source A) G H (param x) =
        profile A H (Density.constA m G) (Density.constEdge m G H) x := by
    rw [Density.model,local_eq hg hx,profile,plain]
  intro z hz
  have hx : 254*z-1 ∈ Ioc (-1:ℝ) 1 := by constructor <;> linarith only [hz.1,hz.2]
  have hr := he _ hx
  rw [show param (254*z-1) = z by unfold param;ring] at hr
  rw [hr]
  refine uniform ht hg hh (bound_a hg hm) (bound_b hg hh m) hε (fun j hj => ?_) hx
  rw [← he _ (interior hj)]
  exact h j hj

end
end VortexM2.Hol
