import VortexM2.PlaneFitCorrect
import VortexM2.MomentsTrace

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}
variable {H : Wall.Poly}
open Fine (scale scale_pos)

variable {ε : ℝ}

def a2 : ℝ := 42740732115573247 / 10^16
def b2 : ℝ := -468984374689705114 / 10^16
def a3 : ℝ := 24975437834720752 / 10^16
def b3 : ℝ := -444863581529766805 / 10^16

structure Fixed (m : ℕ) (G : ℝ → ℝ) (H : Wall.Poly) (ε a b : ℝ) : Prop where
  first : |Moments.fixedA m G - a| ≤ 4*ε
  second : |Moments.fixedB m G H - b| ≤ 10*ε

def Values (Q : ℕ → ℝ) (H : Wall.Poly) (ε a b : ℝ) : Prop :=
  ∀ j < 176, |evaluate Q H a b j| ≤ 69*ε

theorem to_nodes (hg : Frame P G Y) (hl : Flat.Lip P) (hq : Accurate P Q)
    (hh : Hol.short H) (hb : |b| ≤ 100) (hε : residualCap ≤ ε)
    (hf : Fixed m G H ε a b) (hv : Values Q H ε a b) :
    Moments.Nodes m P G H ε := by
  have he : 1/2^77 ≤ ε := le_trans (by norm_num [residualCap]) hε
  apply Moments.Bounds.nodes (a:=a) (b:=b) hg
  refine ⟨hf.first,hf.second,fun j hj => ?_⟩
  have ht := (abs_add_le _ _).trans (add_le_add (evaluate_error hg hl hq hh hb hj a) (hv j hj))
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith only [he])

structure Trace (m : ℕ) (P G : ℝ → ℝ) (H : Wall.Poly) (ε a b : ℝ) : Prop where
  bands : Primitive.Bands m G ε
  fixed : Fixed m G H ε a b
  nodes : Values (value P) H ε a b

theorem trace2 (h : Trace 2 P2 initialNewtonProfile Density.h2 residualCap a2 b2) :
    Moments.Trace 2 P2 initialNewtonProfile Density.h2 residualCap :=
  ⟨h.bands,to_nodes Bridge.frame2 Flat.lip2 (exact_value Bridge.frame2) Hol.short2
    (by rw [abs_le]; norm_num [b2]) le_rfl h.fixed h.nodes⟩

theorem trace3 (h : Trace 3 P3 Solo.F Density.h3 (24/100000000000) a3 b3) :
    Moments.Trace 3 P3 Solo.F Density.h3 (24/100000000000) :=
  ⟨h.bands,to_nodes Bridge.frame3 Flat.lip3 (exact_value Bridge.frame3) Hol.short3
    (by rw [abs_le]; norm_num [b3]) (by norm_num [residualCap]) h.fixed h.nodes⟩

end
end VortexM2.PlaneFit
