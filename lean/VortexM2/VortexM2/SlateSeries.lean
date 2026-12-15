import VortexM2.SlateTone

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def series (b z m : ℕ) := sum24 (tone b z m)
def seriesInt (b z m : ℕ) : ℤ := ∑ i ∈ Finset.range 24, toneInt b z m (i+1)

theorem periodic (b z m : ℕ) : seriesInt b (z%96) m = seriesInt b z m := by
  simp only [seriesInt,toneInt,sineInt,Nat.mul_mod_mod]

theorem series_error {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (z : ℕ) :
    |unit^2 * series b z m - seriesInt b z m| ≤ 120000000000000 := by
  have hh : sum24 (fun n => 1/(n:ℝ)) ≤ 19/5 := by simpa only [one_mul] using harmonic
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ 30000000000000 by norm_num)).trans (by norm_num))
  unfold series seriesInt sum24
  rw [Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i hi => tone_error hb hm (Nat.succ_pos i) (Finset.mem_range.mp hi) z))

theorem series_small {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (z : ℕ) :
    |seriesInt b z m| ≤ 24000000000000000000 := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have h : (∑ _i ∈ Finset.range 24, (1000000000000000000:ℤ)) = 24000000000000000000 := by norm_num
  rw [← h]
  apply Finset.sum_le_sum
  intro i hi
  have hs : |sineInt ((i+1)*z)| ≤ 1000000000 := by exact_mod_cast sine_abs ((i+1)*z)
  have hd : |(damp b m (i+1):ℤ)| ≤ 1000000000 := by
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ damp b m (i+1))]
    exact_mod_cast damp_le hb hm (Finset.mem_range.mp hi)
  rw [toneInt,abs_mul]
  exact mul_le_mul hs hd (abs_nonneg _) (by norm_num)

theorem modes_split (b m k i : ℕ) (hi : i ≤ 48) :
    weight 4 (Mesh.level m) * modes (node i) (node k) (Mesh.level b-Mesh.level m) =
      series b (k+i) m + series b (k+96-i) m := by
  unfold modes series sum24
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have ha : node ((j+1)*(k+i)) = (j+1:ℕ)*(node k+node i) := by
    unfold node;push_cast;ring
  have hz : node ((j+1)*(k+96-i)) =
      (j+1:ℕ)*(node k-node i)+(j+1:ℕ)*(2*Real.pi) := by
    unfold node pitch;push_cast [show i ≤ k+96 by omega];ring
  dsimp only
  rw [mode,mode_eq,tone,tone,ha,hz,Real.sin_add_nat_mul_two_pi,wave]
  ring

def pairInt (b i k m : ℕ) := seriesInt b (k+i) m + seriesInt b (k+96-i) m

theorem pair_error {b : ℕ} (hb : b ≤ 90) (hm : m ≤ 90) (hi : i ≤ 48) (k : ℕ) :
    |unit^2 * (weight 4 (Mesh.level m) * modes (node i) (node k) (Mesh.level b-Mesh.level m)) -
        pairInt b i k m| ≤ 240000000000000 := by
  rw [modes_split _ _ _ _ hi,pairInt,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (series_error hb hm _) (series_error hb hm _)).trans
    (by norm_num))

end
end VortexM2.Slate
