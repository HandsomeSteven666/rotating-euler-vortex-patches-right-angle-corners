import VortexM2.PolarWeight

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

def result (c e : List ℕ) (j : ℕ) := back (total c e j) + FastQ.out e j

def Range (c e : List ℕ) (j : ℕ) :=
  ∀ b, ∀ k < count b, ∀ i, Near c e j b k i

theorem result_error (h : Range c e j) :
    |FastQ.result c e j - result c e j| ≤ 1/2^73 := by
  rw [FastQ.result,result,add_sub_add_right_eq_sub,back_total]
  exact (PlaneFit.total_dist (fun b k hk i => piece_error (h b k hk i) hk)).trans (by norm_num)

theorem valid2 (hj : j < 176) : Range FastQ.c2 FastQ.edges2 j :=
  fun _ _ hk i => valid FastQ.two (FastQ.rows2 ⟨j,hj⟩) hj hk i

theorem valid3 (hj : j < 176) : Range FastQ.c3 FastQ.edges3 j :=
  fun _ _ hk i => valid FastQ.three (FastQ.rows3 ⟨j,hj⟩) hj hk i

def Check (c e : List ℕ) (j : ℕ) (d : ℕ) : Prop :=
  |total c e j * 2^96 + FastQ.edge e j * denom| * d ≤ 67*24*((denom:ℤ)*2^96)

def Tests (c e : List ℕ) (d : ℕ) := ∀ j < 176, Check c e j d

theorem check_error {d : ℕ} (hd : 0 < d) (h : Check c e j d) :
    |result c e j| ≤ 67*(24/(d:ℝ)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hh : |(total c e j:ℝ)*2^96 + (FastQ.edge e j:ℝ)*denom| * (d:ℝ) ≤
      67*24*((denom:ℝ)*2^96) := by unfold Check at h; exact_mod_cast h
  rw [result,back,FastQ.out,div_add_div _ _ denom_pos.ne' (by positivity),
    abs_div,abs_of_pos (mul_pos denom_pos (by positivity)),← mul_div_assoc,
    div_le_div_iff₀ (mul_pos denom_pos (by positivity)) hp,mul_comm (denom:ℝ) (FastQ.edge e j:ℝ)]
  exact hh

end
end VortexM2.Polar
