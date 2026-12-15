import VortexM2.SpanMass

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem direct2 (hd : d ∈ range) (hi : Clip.SourceInt 2 Scalar.old d) :
    direct 2 Scalar.old d ≤ |d*Scalar.total 2 Scalar.old d| * (4/5) := by
  have he := direct_bound (by decide) hi (target2 (include_range hd)) source2
    (z:=1) (a:=27/100) (k:=3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hs => weight2 hs) (fun _ hs => old_lower hs)
    (fun _ hs => by linarith only [(target2 (expand hd hs)).ht.2,hs.1])
  exact direct_le hd (mass2 hd) he (by norm_num) (by norm_num [tailRate])

theorem direct3 (hf : Ridge.Data Solo.F) (hd : d ∈ range) (hi : Clip.SourceInt 3 Solo.F d) :
    direct 3 Solo.F d ≤ |d*Solo.B d| * (4/5) := by
  have he := direct_bound (by decide) hi (target3 (include_range hd)) source3
    (z:=3) (a:=11/20) (k:=3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hs => weight3 (source3 _ hs)) (fun _ hs => (source3 _ hs).lower)
    (fun _ hs => by linarith only [(target3 (expand hd hs)).ht.2,hs.1])
  exact direct_le hd (mass3 hf hd) he (by norm_num) (by norm_num [tailRate])

end
end VortexM2.Span
