import VortexM2.SharpTable

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def divisor (m : ℕ) : ℕ :=
  if m = 5 then 9100 else if m = 6 then 8600 else if m = 7 then 8200 else 1000

def Portion (m : ℕ) := Ioc (1/10000:ℝ) (1/(divisor m:ℝ))

theorem zone {m : ℕ} (hd : d ∈ Portion m) : d ∈ Zone := by
  refine ⟨hd.1,hd.2.trans ?_⟩
  unfold divisor
  split_ifs <;> norm_num

def Bound (m : ℕ) (d k l u : ℝ) : Prop :=
  Cell.bot m d ∈ Icc (37/50*d) (k*d) ∧ Cell.top m d ∈ Icc (l*d) (u*d)

theorem actual_low (m : ℕ) (hd : d ∈ Zone) :
    37/50*d ≤ Cell.bot m d :=
  (Wall.local_cone (Wall.bounds m) ⟨(span hd).1,by linarith [hd.2]⟩).1

theorem bound5 (hd : d ∈ Portion 5) : Bound 5 d (805/1000) (1180/1000) (1210/1000) := by
  have ha := zone hd
  have h0 := ha.1
  have hb := base_floor ha
  have he := phase (span ha)
  have h1 := (Wall.qrange ⟨he.1.le,he.2⟩).2
  have h2 := hd.2
  norm_num [divisor] at h2
  have hu : Wall.bump (Wall.config 5) d = 1/50000 := by
    have h : Wall.cut (Wall.config 5) = 1/10000 := by
      rw [Wall.cut,show (Wall.config 5).divisor = 10000 by rfl]
      norm_num
    rw [Wall.bump,h,min_eq_right h0.le]
    norm_num
  obtain ⟨i,j,k⟩ := local_bounds cert5 ha
  rw [hu] at i j k
  norm_num at i j k
  refine ⟨⟨actual_low _ ha,?_⟩,?_,?_⟩ <;> linarith only [i,j,k,h0,hb,h1,h2]

theorem bound6 (hd : d ∈ Portion 6) : Bound 6 d (800/1000) (1165/1000) (1210/1000) := by
  have ha := zone hd
  have h0 := ha.1
  have hb := base_floor ha
  have he := phase (span ha)
  have h1 := (Wall.qrange ⟨he.1.le,he.2⟩).2
  have h2 := hd.2
  norm_num [divisor] at h2
  have hu : Wall.bump (Wall.config 6) d = 1/50000 := by
    have h : Wall.cut (Wall.config 6) = 1/10000 := by
      rw [Wall.cut,show (Wall.config 6).divisor = 10000 by rfl]
      norm_num
    rw [Wall.bump,h,min_eq_right h0.le]
    norm_num
  obtain ⟨i,j,k⟩ := local_bounds cert6 ha
  rw [hu] at i j k
  norm_num at i j k
  refine ⟨⟨actual_low _ ha,?_⟩,?_,?_⟩ <;> linarith only [i,j,k,h0,hb,h1,h2]

theorem bound7 (hd : d ∈ Portion 7) : Bound 7 d (800/1000) (1148/1000) (1210/1000) := by
  have ha := zone hd
  have h0 := ha.1
  have hb := base_floor ha
  have he := phase (span ha)
  have h1 := (Wall.qrange ⟨he.1.le,he.2⟩).2
  have h2 := hd.2
  norm_num [divisor] at h2
  have hu : Wall.bump (Wall.config 7) d = 1/50000 := by
    have h : Wall.cut (Wall.config 7) = 1/10000 := by
      rw [Wall.cut,show (Wall.config 7).divisor = 10000 by rfl]
      norm_num
    rw [Wall.bump,h,min_eq_right h0.le]
    norm_num
  obtain ⟨i,j,k⟩ := local_bounds cert7 ha
  rw [hu] at i j k
  norm_num at i j k
  refine ⟨⟨actual_low _ ha,?_⟩,?_,?_⟩ <;> linarith only [i,j,k,h0,hb,h1,h2]

theorem bound8 (hd : d ∈ Portion 8) : Bound 8 d (754/1000) (1180/1000) (1190/1000) := by
  have ha := zone hd
  have h0 := ha.1
  have hb := base_floor ha
  have he := phase (span ha)
  have h1 := (Wall.qrange ⟨he.1.le,he.2⟩).2
  have h2 := hd.2
  norm_num [divisor] at h2
  have hu : Wall.bump (Wall.config 8) d = d/5 := by
    have h : Wall.cut (Wall.config 8) = 1/1000 := by
      rw [Wall.cut,show (Wall.config 8).divisor = 1000 by rfl]
      norm_num
    rw [Wall.bump,h,min_eq_left ha.2]
  obtain ⟨i,j,k⟩ := local_bounds cert8 ha
  rw [hu] at i j k
  norm_num at i j k
  refine ⟨⟨actual_low _ ha,?_⟩,?_,?_⟩ <;> linarith only [i,j,k,h0,hb,h1,h2]

end
end VortexM2.Sharp
