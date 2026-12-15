import VortexM2.LogFitDivide

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)
open Block
open Window (gap node)
variable {c : Block}
open Bridge (R)
open Bridge (Frame shift P2 P3)
variable {j : ℕ} {P G : ℝ → ℝ} {Y : ℝ}

def zeta (j : ℕ) := Hol.param (RootGrid.node 176 j)

def input (j : ℕ) (c : Block) (k : ℕ) (i : Fin 32) :=
  shiftCode (Fine.zi j) (logCode c k i)

def sample (j : ℕ) (c : Block) (k : ℕ) (i : Fin 32) :=
  (input j c k i:ℝ) / scale

theorem zeta_mem (hj : j < 176) : zeta j ∈ Ioc (0:ℝ) (1/127) :=
  Hol.param_mem (Hol.interior hj)

theorem zeta_error (hj : j < 176) : |zeta j - Fine.param j| ≤ 1/2^384 := by
  simpa only [zeta,Fine.param,scale,Nat.cast_pow,Nat.cast_ofNat] using Fine.param_error hj

theorem input_error (hj : j < 176) (hk : k < count c) (i : Fin 32) :
    |shift (zeta j) (Real.log (point c k i)) - sample j c k i| ≤ 1/2^379 := by
  have ha := shift_error (zeta_mem hj) (param_mem hj) ((log_top hk i).trans (by norm_num))
    (code_top hk i) (zeta_error hj) (log_small hk i)
  have hb : |shift (Fine.param j) (approxLog c k i) - sample j c k i| ≤ 1/scale :=
    shift_round (z:=Fine.zi j) (l:=logCode c k i) (param_mem hj) (code_top hk i)
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans (by norm_num [scale]))

theorem sample_mem (hj : j < 176) (hk : k < count c) (i : Fin 32) :
    sample j c k i ∈ Ioc (0:ℝ) (1/80) := by
  have hp : 0 < input j c k i := Nat.succ_pos _
  have hs := (safe (param_mem hj) (code_top hk i)).1
  have ha : shift (Fine.param j) (approxLog c k i) ≤ 1/81 := by
    rw [shift, div_le_iff₀ (by linarith only [hs])]
    linarith only [hs, (param_mem hj).2]
  have hb : |shift (Fine.param j) (approxLog c k i) - sample j c k i| ≤ 1/scale :=
    shift_round (z:=Fine.zi j) (l:=logCode c k i) (param_mem hj) (code_top hk i)
  refine ⟨div_pos (by exact_mod_cast hp) scale_pos,?_⟩
  linarith only [ha, (abs_le.mp hb).1, show (1:ℝ)/scale ≤ 1/10000 by norm_num [scale]]

end
end VortexM2.LogFit
