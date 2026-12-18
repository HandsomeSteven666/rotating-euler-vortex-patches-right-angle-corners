import VortexM2.LimeTrim

open Filter Set
namespace VortexM2.Lime
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Clover (branch admissible derivative form_eq transfer pair pieceAt primitive Track ray ceiling floor)

variable {ε δ : ℝ} {w : Witness} {p₀ : Bool}

theorem check_sound (hp : Profile m F M) (hl : budget x ≤ R) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d))
    (hc : w.Check m k F d (vertex m F d p₀) x ε δ) :
    let u := vertex m F d p₀
    ∃ v, HasDerivAt (w.value m k F d u) v x ∧
      ‖branch m k F d u x-v‖ ≤ ε*R+δ := by
  obtain ⟨dz,db,dp,dq,hz,hb,hp',hq,hg,hh⟩ := hc
  obtain ⟨ha,hs,_⟩ := admissible hp.order.1 hp.graph.frame hd hx k p₀
  have hu := (rate hp hd hx k p₀).trans hl
  have hm := hp.order.1
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨_,derivative hz hb hp' hq ha hs,?_⟩
  rw [branch,form_eq (div_pos hd.1 hn)]
  exact transfer hu hg hh

variable {pack : Packet}

theorem pair_bound (hl : budget x ≤ R) (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d))
    (hc : ∀ p, (pack k p).Check m k F d (vertex m F d p) x ε δ) :
    ∃ v, HasDerivAt (pair pack m F d k) v x ∧ |pieceAt m F d k x-v| ≤ 2*(ε*R+δ) := by
  obtain ⟨v,hv,he⟩ := check_sound hp hl hd hx (hc false)
  obtain ⟨w,hw,hf⟩ := check_sound hp hl hd hx (hc true)
  refine ⟨(v+w).re,Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv.add hw),?_⟩
  change |(branch m k F d (vertex m F d false) x+branch m k F d (vertex m F d true) x).re-
    (v+w).re| ≤ _
  rw [← Complex.sub_re,add_sub_add_comm,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add he hf))

theorem certify (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : floor ≤ a) (hab : a ≤ b) (hb : b ≤ ceiling d)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p, (pack k p).Check m k F d (vertex m F d p) x ε δ) :
    Track (ray m F d) a b (primitive pack m F d b-primitive pack m F d a)
      (m*(2*(ε*budget a+δ))*(b-a)) := by
  apply Track.step _ hab
  intro x hx
  have hh (k : ℕ) (hk : k ∈ Finset.range m) :=
    pair_bound (budget_mono hx.1) hp hd (Icc_subset_Icc ha hb hx) (hc x hx k (Finset.mem_range.mp hk))
  let v := fun k => deriv (pair pack m F d k) x
  have h (k : ℕ) (hk : k ∈ Finset.range m) :
      HasDerivAt (pair pack m F d k) (v k) x ∧ |pieceAt m F d k x-v k| ≤ 2*(ε*budget a+δ) := by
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

theorem segment (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ ceiling d)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p,
      Ash.Check (pack k p) m k (Sepal.source m) F d x p ε δ) :
    Ash.Path m F d a b pack pack 0 (m*(2*(ε*budget a+δ))*(b-a)) := by
  rw [Ash.Path,add_zero]
  apply certify (pack:=Maple.scaled m d (Ash.packAt m d pack)) hp hd (begins.trans ha) hab hb
  intro x hx k hk p
  have ht := Icc_subset_Icc (begins.trans ha) hb hx
  exact Maple.sound hp.graph hd ht
    (Ash.sound hp.order.1 hd.1 (Clover.floor_pos.trans_le ht.1) (hc x hx k hk p))

theorem finish {v : Packet} (h : Ash.Path m F (Limit.angle (place i x)) start
    (ceiling (Limit.angle (place i x))) pack v s ε)
    (he : let d := Limit.angle (place i x)
          ε+|Ash.value m F v d (ceiling d)-Ash.value m F pack d start+s-table m i x|
            ≤ 79/10^14) :
    let d := Limit.angle (place i x)
    Track (ray m F d) start (ceiling d) (table m i x) (79/10^14) :=
  Track.round h he

end
end VortexM2.Lime
