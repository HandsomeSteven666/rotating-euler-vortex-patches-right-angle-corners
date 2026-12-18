import VortexM2.CloverBranch
import VortexM2.CloverTrack

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {ε δ : ℝ} {w : Witness} {p₀ : Bool}

theorem check_sound (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d))
    (hc : w.Check m k F d (vertex m F d p₀) x ε δ) :
    let u := vertex m F d p₀
    ∃ v, HasDerivAt (w.value m k F d u) v x ∧
      ‖branch m k F d u x-v‖ ≤ ε*2^15+δ := by
  obtain ⟨dz,db,dp,dq,hz,hb,hp,hq,hl,hh⟩ := hc
  obtain ⟨ha,hs,hu⟩ := admissible hm hg hd hx k p₀
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨_,derivative hz hb hp hq ha hs,?_⟩
  rw [branch,form_eq (div_pos hd.1 hn)]
  exact transfer hu hl hh

abbrev Packet := ℕ → Bool → Witness

def pair (w : Packet) (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (k : ℕ) (x : ℝ) :=
  ((w k false).value m k F d (vertex m F d false) x +
    (w k true).value m k F d (vertex m F d true) x).re

def primitive (w : Packet) (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  ∑ k ∈ Finset.range m, pair w m F d k x

def pieceAt (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (k : ℕ) (x : ℝ) :=
  combined (d/m) (mfoldPolarPoint m d (F d)) (direction m k (d*x)) (rad m (F (d*x)))

variable {pack : Packet}

theorem pair_bound (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d))
    (hc : ∀ p, (pack k p).Check m k F d (vertex m F d p) x ε δ) :
    ∃ v, HasDerivAt (pair pack m F d k) v x ∧ |pieceAt m F d k x-v| ≤ 2*(ε*2^15+δ) := by
  obtain ⟨v,hv,he⟩ := check_sound hm hg hd hx (hc false)
  obtain ⟨w,hw,hf⟩ := check_sound hm hg hd hx (hc true)
  refine ⟨(v+w).re,Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv.add hw),?_⟩
  change |(branch m k F d (vertex m F d false) x+branch m k F d (vertex m F d true) x).re-
    (v+w).re| ≤ _
  rw [← Complex.sub_re,add_sub_add_comm,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add he hf))

theorem certify (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : floor ≤ a) (hab : a ≤ b) (hb : b ≤ ceiling d)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p, (pack k p).Check m k F d (vertex m F d p) x ε δ) :
    Track (ray m F d) a b (primitive pack m F d b-primitive pack m F d a)
      (m*(2*(ε*2^15+δ))*(b-a)) := by
  apply Track.step _ hab
  intro x hx
  have hh (k : ℕ) (hk : k ∈ Finset.range m) :=
    pair_bound hm hg hd (Icc_subset_Icc ha hb hx) (hc x hx k (Finset.mem_range.mp hk))
  let v := fun k => deriv (pair pack m F d k) x
  have h (k : ℕ) (hk : k ∈ Finset.range m) :
      HasDerivAt (pair pack m F d k) (v k) x ∧ |pieceAt m F d k x-v k| ≤ 2*(ε*2^15+δ) := by
    obtain ⟨z,hz,hb⟩ := hh k hk
    rw [show v k = z from hz.deriv]
    exact ⟨hz,hb⟩
  refine ⟨_,HasDerivAt.sum (A:=pair pack m F d) (A':=v) (u:=Finset.range m)
    (fun i hi => (h i hi).1),?_⟩
  change |(∑ k ∈ Finset.range m, pieceAt m F d k x)-∑ k ∈ Finset.range m, v k| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun k hk => (h k hk).2)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end
end VortexM2.Clover
