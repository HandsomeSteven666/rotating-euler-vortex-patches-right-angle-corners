import VortexM2.GridDegree
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace VortexM2.GridProof
open Set
variable {ι : Type} [Fintype ι]

theorem compact_fixed {E : Type} [MetricSpace E] {K : Set E}
    (hk : IsCompact K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x ∈ K, dist (f x) x ≤ ε) : ∃ x ∈ K, f x = x := by
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn hne (f := fun x => dist (f x) x)
    (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_id))
  refine ⟨x,hx,dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  by_contra he
  have hp := lt_of_not_ge he
  obtain ⟨y,hy,h⟩ := ha _ (half_pos hp)
  exact (not_lt_of_ge (hm hy)) (h.trans_lt (half_lt_self hp))

abbrev Box (ι : Type) := Icc (0 : ι → ℝ) 1
noncomputable def embed (N : ℕ) (x : Point ι) : ι → ℝ := fun i => x i / (N:ℝ)

omit [Fintype ι] in
theorem embed_mem {N : ℕ} (hn : 0 < (N:ℝ)) {x : Point ι} (h : ∀ i, x i ≤ N) :
    embed N x ∈ Box ι :=
  ⟨fun i => div_nonneg (Nat.cast_nonneg _) hn.le,
    fun i => (div_le_one hn).mpr (by exact_mod_cast h i)⟩

theorem close {N : ℕ} (hn : 0 < (N:ℝ)) {t : List (Point ι)}
    (h : SmallCell N t) {x y : Point ι} (hx : x ∈ t) (hy : y ∈ t) :
    dist (embed N x) (embed N y) ≤ 1/(N:ℝ) := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 1/(N:ℝ))).mpr
  intro i
  have h1 : (x i:ℝ) ≤ y i + (1:ℝ) := by exact_mod_cast h.2 x hx y hy i
  have h2 : (y i:ℝ) ≤ x i + (1:ℝ) := by exact_mod_cast h.2 y hy x hx i
  simp only [embed]
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hn.le

theorem brouwer {f : (ι → ℝ) → (ι → ℝ)} (hf : ContinuousOn f (Box ι))
    (hmap : MapsTo f (Box ι) (Box ι)) : ∃ x ∈ Box ι, f x = x := by
  classical
  have hk : IsCompact (Box ι) := isCompact_Icc
  have hz : (0 : ι → ℝ) ∈ Box ι := ⟨le_rfl,fun _ => zero_le_one⟩
  apply compact_fixed hk ⟨_,hz⟩ hf
  intro ε hε
  let r (x : ι → ℝ) := f x - x
  have hur : UniformContinuousOn r (Box ι) := hk.uniformContinuousOn_of_continuous
    (hf.sub continuousOn_id)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hur ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let N := n+1
  have hn0 : 0 < (N:ℝ) := by unfold N; positivity
  have hδ' : 1/(N:ℝ) < δ := by simpa [N] using hn
  let a (i : ι) (x : Point ι) : ℤ :=
    if x i = 0 then 0 else if x i = N then 1 else if 0 < r (embed N x) i then 0 else 1
  let l := (Finset.univ : Finset ι).toList
  have ha : Faces N l a := by
    intro i _ x
    constructor
    · intro h; simp [a,h]
    · intro h; simp [a,h,N]
  obtain ⟨t,hcell,ht⟩ := mixed (Finset.nodup_toList _) ha
  have he (x : Point ι) (hx : x ∈ t) := embed_mem hn0 (hcell.1 x hx)
  have hi (i : ι) : i ∈ l := by simp [l]
  by_cases hnil : t = []
  · exact ⟨0,hz,(dist_pi_le_iff hε.le).mpr fun i =>
      False.elim (ht i (hi i) ⟨0,by simp [hnil]⟩)⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil t hnil
  refine ⟨embed N x,he x hx,?_⟩
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le]
  intro i
  have hloc (y : Point ι) (hy : y ∈ t) :
      |r (embed N x) i - r (embed N y) i| < ε := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans_lt
      (hclose _ (he x hx) _ (he y hy) ((close hn0 hcell hx hy).trans_lt hδ'))
  by_contra hgt
  have heps : ε < |r (embed N x) i| := lt_of_not_ge hgt
  apply ht i (hi i)
  rcases lt_abs.mp heps with hp|hm
  · refine ⟨0,fun y hy => ?_⟩
    have hpos : 0 < r (embed N y) i := by linarith [(abs_lt.mp (hloc y hy)).2]
    have hne : y i ≠ N := by
      intro h
      have h1 : embed N y i = 1 := by simp [embed,h,hn0.ne']
      exact (not_lt_of_ge ((show f (embed N y) i ≤ 1 from (hmap (he y hy)).2 i).trans_eq h1.symm))
        (sub_pos.mp hpos)
    simp [a,hne,hpos]
  · refine ⟨1,fun y hy => ?_⟩
    have hneg : r (embed N y) i < 0 := by linarith [(abs_lt.mp (hloc y hy)).1]
    have hne : y i ≠ 0 := by
      intro h
      have h1 : embed N y i = 0 := by simp [embed,h]
      exact (not_lt_of_ge (h1.trans_le (show 0 ≤ f (embed N y) i from (hmap (he y hy)).1 i)))
        (sub_neg.mp hneg)
    simp [a,hne,not_lt.mpr hneg.le]

#print axioms brouwer
end VortexM2.GridProof
