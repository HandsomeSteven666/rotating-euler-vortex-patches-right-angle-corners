import VortexM2.OffsetLinear

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

theorem clipping (h : Rate P u v) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hc : Continuous F) (hd : ContinuousOn P (Icc 0 Real.pi))
    (hs : s ∈ Ioc 0 Real.pi) :
    |Margin.mixed m F P s-profile m F P s| ≤ penalty u v (cut m) (corner m) := by
  have hi : Integrable (kernel m F P (cut m) (corner m) s) phaseMeasure :=
    (kernel_cont m hc hd s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr := cut_mem m
  have hp := corner_mem m
  have hg := integral_gap (term_meas m hf.meas h.measurable s) hi
    (((cover_int s (cut m)).const_mul (u*cut m)).add'' ((Clip.extra_int m hf hp.1).const_mul v))
    ((regular_ae s).mono fun _ hh => h.pointwise hm hf hs hr.1 hp.1 hh)
  rw [integral_add ((cover_int s (cut m)).const_mul (u*cut m)) ((Clip.extra_int m hf hp.1).const_mul v),
    integral_const_mul,integral_const_mul,cover_mass hs hr] at hg
  have ha := mul_le_mul_of_nonneg_left (Clip.fee0_bounds m hf hp).2 h.bounds.1
  rw [Clip.fee0] at ha
  rw [Margin.mixed,profile,abs_le,penalty]
  constructor <;> linarith only [hg.1,hg.2,ha]


variable {M A : ℝ}

/-- A single linear enclosure integrates the omitted interval. -/
theorem omit_origin (h : Prism.Order m F) (hf : Continuous F)
    (hc : ContinuousOn P (Icc 0 Real.pi)) (hp : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ M)
    (hs : s ∈ Ioc 0 Real.pi) (hr : r ∈ Icc 0 (s/2))
    (ht : Table (fun t l k => remainder m F P s t ∈ Icc l k) r Real.pi a b) :
    mass (remainder m F P s) ∈ Icc (a-32*M*r^2) (b+32*M*r^2) := by
  have hv : Table (fun t l k => remainder m F P s t ∈ Icc l k) 0 r
      (amount 0 (-64*M) 0 r) (amount 0 (64*M) 0 r) := by
    apply Table.leaf hr.1
    intro t hx
    have he := abs_le.mp (small h hp hs (Ioc_subset_Ioc le_rfl hr.2 hx))
    rw [line,line,zero_add,zero_add,neg_mul,neg_mul]
    exact he
  have hu := Table.join (show r ∈ Icc (0:ℝ) Real.pi from
    ⟨hr.1,by linarith only [hr.2,hs.1,hs.2]⟩) hv ht
  have hi : Integrable (remainder m F P s) phaseMeasure :=
    (remainder_cont m hf hc s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := (hu.integral hi.aestronglyMeasurable (Eventually.of_forall fun _ _ _ hx => hx)).2
  rwa [show amount 0 (-64*M) 0 r+a = a-32*M*r^2 by unfold amount;ring,
    show amount 0 (64*M) 0 r+b = b+32*M*r^2 by unfold amount;ring] at he

def start (m : ℕ) : ℝ := if m = 2 then 1/65536 else 1/3072

theorem estimate (h : Prism.Order m F) (hf : Continuous F)
    (hc : ContinuousOn P (Icc 0 Real.pi)) (hp : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ M)
    (hq : Rate P u v) (hb : penalty u v (cut m) (corner m)+32*M*(start m)^2 ≤ ε)
    (hs : s ∈ Ioc 0 Real.pi) (hr : start m ∈ Icc 0 (s/2)) (hA : mass P = A)
    (ht : Table (fun t l k => remainder m F P s t ∈ Icc l k) (start m) Real.pi a b) :
    Margin.mixed m F P s ∈ Icc (fixed m F P s A+a-ε) (fixed m F P s A+b+ε) := by
  have hv := omit_origin h hf hc hp hs hr ht
  have hm : 2 ≤ m := by rcases h.small with h|h <;> omega
  have he := clipping hq hm h.hf hf hc hs
  rw [profile_eq m hf hc s,hA,abs_le] at he
  constructor <;> linarith only [hv.1,hv.2,he.1,he.2,hb]

end
end VortexM2.Offset
