import VortexM2.BoundaryLogRange

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

def segment (m : ℕ) (F : ℝ → ℝ) (a b : ℝ) (j : ℕ) :=
  ∫ s in Ioc a b, modes m F a s j ∂phaseMeasure

theorem rescale (hb : 0 < b) (m : ℕ) (F : ℝ → ℝ) (a s : ℝ) (j : ℕ) :
    modes m F a s j = (a/b)^j * modes m F b s j := by
  have he (c : ℂ) (r : ℝ) :
      pole (width m a) c r = ((a/b:ℝ):ℂ) * pole (width m b) c r := by
    rw [pole,pole,← mul_div_assoc,← mul_assoc,← Complex.ofReal_mul,width,width,
      ← mul_div_assoc,div_mul_cancel₀ _ hb.ne']
  rw [modes,modes,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mode,mode,he,mul_pow,← Complex.ofReal_pow,mul_left_comm,Complex.re_ofReal_mul]

theorem stitch (hm : 1 ≤ m) (hf : Measurable F) (ha : 0 < a) (hb : a ≤ b) (j : ℕ) :
    moment m F a j = segment m F a b j + (a/b)^j * moment m F b j := by
  have hi := modes_int hm hf ha j
  have he : Ioc a b ∪ Ioi b = Ioi a := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    exact ⟨fun h => h.elim And.left (fun h' => hb.trans_lt h'),
      fun h => (le_or_gt x b).imp_left (fun h' => ⟨h,h'⟩)⟩
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr (fun _ hs hx => (not_lt.mpr hs.2) hx)
  have hx := hi.mono_set (show Ioc a b ⊆ Ioi a from fun _ h => h.1)
  have hy := hi.mono_set (Ioi_subset_Ioi hb)
  rw [moment,← he,setIntegral_union hd measurableSet_Ioi hx hy,segment,moment,
    ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => rescale (ha.trans_le hb) m F a s j)

theorem recycle_bound (ha : 0 < a) (hb : a ≤ b) (j : ℕ) (v w : ℝ) :
    |(a/b)^j*v-(a/b)^j*w| ≤ |v-w| := by
  have hp := ha.trans_le hb
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (by positivity) ((div_le_one hp).mpr hb))

end
end VortexM2.BoundaryLog
