import VortexM2.FastQKernel

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

open Density (pack last high mass half)

theorem last_zero : last 0 = 0 := by
  rw [last,zero_add,Int.emod_eq_of_lt Density.half_pos.le
    (by rw [Density.radix];linarith only [Density.half_pos] : half < Density.radix),sub_self]

theorem unpack_zero (n : ℕ) (x : ℝ) : val (unpack n 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unpack,last_zero,show high 0 = 0 by simp [high,last_zero],val,ih]
    simp

theorem decode (n : ℕ) (x : ℝ) (hm : mass A < half)
    (hp : (Disk.pair n (pack A)).1 < half) :
    val (unpack n (pack A)) x = val A x := by
  induction n generalizing A with
  | zero =>
    rw [Disk.pair] at hp
    split at hp
    · rename_i he
      have hz := Density.zero hm he
      have h₀ : val A x = 0 := by
        clear hm hp he
        induction A with
        | nil => rfl
        | cons a p ih =>
          have hl := Density.mass_pos p
          rw [mass] at hz
          rw [val,ih (by omega),show a = 0 by omega]
          simp
      exact h₀.symm
    · change Density.radix < half at hp
      rw [Density.radix] at hp
      linarith only [hp,Density.half_pos]
  | succ n ih =>
    cases A with
    | nil => exact unpack_zero (n+1) x
    | cons a A =>
      obtain ⟨ha,hb⟩ := Density.read hm
      simp only [Disk.pair,hb,ha] at hp
      have hf := Disk.pair_pos n (pack A)
      rw [unpack,ha,hb,val,val,ih (Density.drop hm) (by omega)]

theorem read_eval (ht : Atlas.test A = true) (x : ℝ) :
    val (unpack 97 (Atlas.raw A 0)) x = val (Atlas.vector A 0) x := by
  simp only [Atlas.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ht
  have he := ht.2 0 (by decide)
  simp only [Atlas.cell,Bool.and_eq_true,decide_eq_true_eq,← Atlas.pack_vector] at he
  rw [← Atlas.pack_vector]
  exact decode _ _ ((Atlas.vector_cost (by decide) A).trans_lt ht.1) he.1.1

end
end VortexM2.FastQ
