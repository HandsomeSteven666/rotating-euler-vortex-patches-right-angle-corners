import VortexM2.ReachGrid

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

variable {l r₁ : ℝ} {G : ℝ → ℝ}

structure Aligned (d : ℝ) (q : Grid a b) (g : Grid l r₁) : Prop where
  number : q.count = g.count
  edge : ∀ i, q.edge i = d*g.edge i

theorem aligned_eval (hd : 0 < d) {q : Grid a b} {g : Grid l r₁} (ha : Aligned d q g)
    (F : ℝ → ℝ) :
    q.eval (fun s => F (s/d)/d) = g.eval F := by
  rw [Grid.eval,Grid.eval,ha.number]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : q.width i = d*g.width i := by
    rw [Grid.width,Grid.width,ha.edge,ha.edge,mul_sub]
  rw [Moments.value,Moments.value,hw,ha.edge,FarQuad.rule,FarQuad.rule,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs (t : ℝ) : Moments.arg (d*g.edge i) (d*g.width i) t/d =
      Moments.arg (g.edge i) (g.width i) t := by
    rw [div_eq_iff hd.ne',Moments.arg,Moments.arg]
    ring
  rw [hs]
  field_simp
  ring

theorem scale_ramp (d : ℝ) (i n : ℕ) : ramp d n i = d*ramp 1 n i := by
  rw [ramp,ramp,pad,pad]
  ring

def first : Grid (pad 1) (low 1) :=
  reflected (lowerGrid zero_lt_one (by decide : 0 < 10))

def second : Grid (1+pad 1) 96 :=
  rise (o:=1) zero_lt_one (by decide : 0 < 10) (by rw [min_eq_left (by norm_num [pad])])
    (N:=87) (by rw [ramp_node (by decide : 0 < 10)];norm_num [pad])

theorem lower_eq (hd : 0 < d) (i : ℕ) :
    (lowerGrid hd (by decide : 0 < 10)).edge i =
      d*(lowerGrid zero_lt_one (by decide : 0 < 10)).edge i := by
  change min (0+ramp d 10 i) (d/2) = d*min (0+ramp 1 10 i) (1/2)
  rw [zero_add,zero_add,scale_ramp d,mul_min_of_nonneg _ _ hd.le]
  congr 1
  ring

theorem align_first (hd : d ∈ Ioc 0 Real.pi) :
    Aligned d (Reach.narrow hd).first first := by
  refine ⟨rfl,fun i => ?_⟩
  let q := lowerGrid hd.1 (by decide : 0 < 10)
  let g := lowerGrid zero_lt_one (by decide : 0 < 10)
  change reflectNode q i = d*reflectNode g i
  have hn : q.count = g.count := rfl
  rw [reflectNode,reflectNode,hn]
  split
  · exact lower_eq hd.1 i
  rw [mul_sub,← show q.edge (2*g.count-i) = d*g.edge (2*g.count-i) from lower_eq hd.1 _]
  ring

theorem align_second (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/3072) :
    Aligned d (Reach.narrow hd).second second := by
  refine ⟨rfl,fun i => ?_⟩
  change min (d+ramp d 10 i) (top d) = d*min (1+ramp 1 10 i) 96
  rw [top,min_eq_left (by linarith only [hl,Real.pi_gt_three] : 96*d ≤ Real.pi),
    scale_ramp d,mul_min_of_nonneg _ _ hd.1.le,mul_add,mul_one,mul_comm d 96]

end
end VortexM2.Canopy
