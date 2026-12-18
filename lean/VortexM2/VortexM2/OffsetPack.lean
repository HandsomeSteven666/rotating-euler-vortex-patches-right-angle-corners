import VortexM2.OffsetData

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

def dot (i : Dozen.Id) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 8, (Dozen.data.getD i []).getD j 0 * bank2.getD (j+k) 0

theorem packed_check : packedB.length = 12 ∧ packedH.length = 12 ∧
    ∀ i : Fin 12, packedB.getD i 0 = dot i 2 ∧ packedH.getD i 0 = dot i 10 := by
  decide +kernel

def packed (i : Dozen.Id) : RowData :=
  ⟨read bank2 0,read bank2 1,read packedB i,read packedH i⟩

theorem dot_eq (i : Dozen.Id) (k : ℕ) :
    (dot i k : ℝ)/2^60 = collect i (fun j => read bank2 (j+k)) := by
  rw [dot,Int.cast_sum,Finset.sum_div,collect]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,mul_div_assoc]
  rfl

theorem packed_eq (i : Dozen.Id) : packed i = bankTwo.column i := by
  obtain ⟨hb,hh⟩ := packed_check.2.2 i
  have he : read packedB i = collect i (fun j => read bank2 (j+2)) := by
    rw [read,hb,dot_eq]
  have hf : read packedH i = collect i (fun j => read bank2 (j+10)) := by
    rw [read,hh,dot_eq]
  rw [packed,he,hf]
  rfl

end
end VortexM2.Offset
