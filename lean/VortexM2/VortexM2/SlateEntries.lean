import VortexM2.SlateMaximum

open Set MeasureTheory Filter
namespace VortexM2.Slate
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth Mesh
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem column_eq (d z : ℕ) : column d z = form 91 (seriesInt d z) := by
  simp only [column,addUp_eq,lookup_eq,exps,evaluate_eq,form,seriesInt,toneInt,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem side_eq (d i k : ℕ) : side d i k = form 91 (pairInt d i k) := by
  unfold side
  rw [lookup_eq,lookup_eq,column_eq,column_eq,← form_add]
  simp only [periodic,pairInt]
  rfl

theorem form_constant (c : ℤ) : form 91 (fun _ => c) = c*(ones:ℤ) := by
  rw [ones_eq,← form_mul]
  simp only [mul_one]

def wingVal (d i k m : ℕ) := 50*scale + 75*pairInt d i k m
def centerVal (k m : ℕ) :=
  156*scale + (48-(k:ℤ))*lin m - 75*(pairInt 90 48 k m + pairInt 0 0 k m)

theorem wing_rep {d : ℕ} (hd : d ≤ 90) (i k : ℕ) : rep (wingVal d i k) (wing d i k) := by
  have hp : 0 ≤ form 91 (wingVal d i k) := by
    apply form_nn
    intro m hm
    have he := abs_le.mp (pair_abs hd (show m ≤ 90 by omega) i k)
    unfold wingVal scale
    omega
  have he : form 91 (wingVal d i k) = 50*scale*(ones:ℤ) + 75*side d i k := by
    unfold wingVal
    rw [form_add,form_constant,form_mul,side_eq]
  rw [rep,wing,← he,Int.toNat_of_nonneg hp]

theorem center_rep (h : k₀ ≤ 48) : rep (centerVal k₀) (center k₀) := by
  have hp : 0 ≤ form 91 (centerVal k₀) := by
    apply form_nn
    intro m hm
    have hn : m ≤ 90 := by omega
    have ha := abs_le.mp (pair_abs (show 90 ≤ 90 by omega) hn 48 k₀)
    have hb := abs_le.mp (pair_abs (show 0 ≤ 90 by omega) hn 0 k₀)
    have hc := mul_le_mul (show |48-(k₀:ℤ)| ≤ 48 by rw [abs_le];omega)
      (lin_le hn) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,abs_le] at hc
    unfold centerVal
    unfold scale at hc ⊢
    omega
  have he : form 91 (centerVal k₀) = 156*scale*(ones:ℤ) + (48-(k₀:ℤ))*evaluate lin 91 -
      75*(side 90 48 k₀ + side 0 0 k₀) := by
    unfold centerVal
    rw [form_sub,form_add,form_constant,form_mul,form_mul,form_add,side_eq,side_eq,evaluate_eq]
  rw [rep,center,← he,Int.toNat_of_nonneg hp]

theorem entry_rep (i j : ℕ) (h : k₀ ≤ 48) : rep (point i j k₀) (entry i j k₀) := by
  simp only [entry,lookup_eq]
  apply (((center_rep h).add (wing_rep (by decide : 25 ≤ 90) i k₀)).add
    (wing_rep (by decide : 40 ≤ 90) j k₀)).congr
  intro m _
  unfold centerVal wingVal point estimate bias;ring

end
end VortexM2.Slate
