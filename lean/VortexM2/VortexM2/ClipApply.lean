import VortexM2.ClipSmooth
import VortexM2.ClipMixed
import VortexM2.SoloProxy

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

theorem source2 (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : SourceInt 2 Scalar.old d := by
  have hc : Sector.Cap Scalar.old (16/5) 2 := by
    intro s hs
    obtain ⟨h1,h2,h3⟩ := oldCenter_wide_cone hs
    exact ⟨h1,h3,h2⟩
  exact Sector.source_int (m:=2) (by decide) ⟨hd.1.le,hd.2⟩ (hc d hd).1
    (clampedCandidate_continuous oldCoefficients).measurable hc
    (show Measurable (fun s : ℝ => s) from measurable_id) zero_le_one
    (fun _ hs => by rw [abs_of_pos hs.1,one_mul])

theorem source3 (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : SourceInt 3 Solo.F d := Solo.raw_int hd

abbrev Two := Rows 2 Scalar.old Dozen.blend (107/125)
abbrev Three := Rows 3 Solo.F single (17/20)

theorem bound2 (hf : Ridge.Data Scalar.old) (h : Margin.Floor2) (he : Two) :
    Dozen.Bound := by
  have hi := blend_int h
  have ht := test_of_rows hf source2 hi he
  intro d hd
  obtain ⟨r,a,b,hb⟩ := ht d hd
  exact check hf hd (by constructor <;> norm_num) (source2 d hd) (hi d) hb

theorem bound3 (hf : Ridge.Data Solo.F) (h : Margin.Est) (he : Three) :
    Solo.Bound := by
  have hi := single_int h
  have ht := test_of_rows hf source3 hi he
  intro d hd
  obtain ⟨r,a,b,hb⟩ := ht d hd
  have hx : Solo.defect d = exactRow 3 Solo.F (single d) d := by
    funext s
    rw [Solo.defect,exactRow,single,mul_assoc (d*Solo.B d)]
  rw [hx]
  exact check hf hd (by constructor <;> norm_num) (source3 d hd) (hi d) hb

end
end VortexM2.Clip
