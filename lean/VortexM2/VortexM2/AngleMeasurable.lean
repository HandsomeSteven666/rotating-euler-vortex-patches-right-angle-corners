import VortexM2.AngleHorner

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

theorem cut_mono (G : ℝ → ℝ) : Monotone (cutHeight G) := by
  intro a b hab
  apply csInf_le_csInf
  · refine ⟨0,?_⟩
    rintro s (rfl|hs)
    · exact Real.pi_pos.le
    exact hs.1.1.le
  · exact ⟨_,mem_insert _ _⟩
  rintro s (rfl|hs)
  · exact mem_insert _ _
  exact mem_insert_of_mem _ (show s ∈ {x : ℝ | x ∈ Ioc 0 Real.pi ∧ a ≤ G x}
    from ⟨hs.1,hab.trans hs.2⟩)

variable {f g : ℝ → ℝ}

theorem base_measurable (n : ℕ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => base n (f x) (g x)) := by
  simp only [base,origin,sub_zero,prim,radial,member,arg]
  have ha := Real.continuous_arctan.measurable
  fun_prop

theorem fold_measurable (n : ℕ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => fold n (f x) (g x)) := by
  apply Measurable.ite (measurableSet_le hg measurable_const) (base_measurable n hf hg)
  have hm : Measurable (fun x => 2*mean (f x)) := by unfold mean; fun_prop
  exact hm.sub (base_measurable n hf (measurable_const.sub hg))

def slice (n m : ℕ) (G : ℝ → ℝ) (d t y : ℝ) :=
  formula n m d t (height m t) (cutHeight G y) y

theorem measurable (n m : ℕ) (G : ℝ → ℝ) (d t : ℝ) :
    Measurable (slice n m G d t) := by
  have h := (cut_mono G).measurable
  have ht : Measurable (fun y : ℝ => t-y) := measurable_const.sub measurable_id'
  have i := fold_measurable n measurable_id' h
  have j := fold_measurable n ht (h.sub (measurable_const (a := d)))
  have k := fold_measurable n ht (h.add (measurable_const (a := d)))
  have hu : Measurable (fun y => mass y (cutHeight G y)) := by
    unfold mass
    have ha := Real.continuous_arctan.measurable
    fun_prop
  unfold slice formula pairSum mean weight
  fun_prop

end
end VortexM2.Angle
