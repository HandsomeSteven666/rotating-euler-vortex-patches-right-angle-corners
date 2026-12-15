import VortexM2.FiveBandCost

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

theorem rhoT : Real.exp (-level) ∈ Icc (3328710/10000000) (3328711/10000000) := by
  have he : Real.exp level ∈ Icc (30041660239/10000000000) (30041660240/10000000000) := by
    have h := Arch.exp_bounds (arg := (11/10)) (l := 30041660239/10000000000) (h := 30041660240/10000000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num [level,roof,rate] at h ⊢
    exact h
  rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem rhoR : Real.exp (-roof) ∈ Icc (578443/10000000) (578444/10000000) := by
  have he : Real.exp roof ∈ Icc (172877818405/10000000000) (172877818406/10000000000) := by
    have h := Arch.exp_bounds (arg := (57/20)) (l := 172877818405/10000000000) (h := 172877818406/10000000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num [level,roof,rate] at h ⊢
    exact h
  rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem rhoG : Real.exp (-(roof-level)) ∈ Icc (1737739/10000000) (1737740/10000000) := by
  have he : Real.exp (roof-level) ∈ Icc (57546026760/10000000000) (57546026761/10000000000) := by
    have h := Arch.exp_bounds (arg := ((57/20)-(11/10))) (l := 57546026760/10000000000) (h := 57546026761/10000000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num [level,roof,rate] at h ⊢
    exact h
  rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wT : weight 5 level ∈ Icc (6440364/10000000) (6440365/10000000) := by
  have he : Real.exp (rate*level) ∈ Icc (15527072185/10000000000) (15527072186/10000000000) := by
    have h := Arch.exp_bounds (arg := ((2/5)*(11/10))) (l := 15527072185/10000000000) (h := 15527072186/10000000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num [level,roof,rate] at h ⊢
    exact h
  change Real.exp (-rate*level) ∈ _
  rw [neg_mul]
  rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

theorem wR : weight 5 roof ∈ Icc (3198190/10000000) (3198191/10000000) := by
  have he : Real.exp (rate*roof) ∈ Icc (31267683651/10000000000) (31267683652/10000000000) := by
    have h := Arch.exp_bounds (arg := ((2/5)*(57/20))) (l := 31267683651/10000000000) (h := 31267683652/10000000000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    norm_num [level,roof,rate] at h ⊢
    exact h
  change Real.exp (-rate*roof) ∈ _
  rw [neg_mul]
  rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [he.1,he.2]

end
end VortexM2.Five
