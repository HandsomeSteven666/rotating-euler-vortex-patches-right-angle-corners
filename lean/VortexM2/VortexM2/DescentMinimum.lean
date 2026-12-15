import VortexM2.DescentChain

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}

/-- A metric variational principle on a complete space. The limit can only
have a successor at distance zero. -/
theorem minimum [CompleteSpace X] (hc : Continuous a) (ha : ∀ x, 0 ≤ a x) (x : X) :
    ∃ z, Next a x z ∧ ∀ y, Next a z y → a z ≤ a y := by
  choose step hnext hval using fun (n : ℕ) (w : X) => pick ha w n
  let u : ℕ → X := Nat.rec x step
  have hu (n : ℕ) : Next a (u n) (u (n+1)) := hnext n (u n)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy ha hu)
  have hn (n : ℕ) : Next a (u n) z := by
    apply le_of_tendsto ((tendsto_const_nhds (x := u n) |>.dist hz).add
      ((hc.tendsto z).comp hz))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact chain hu hm
  refine ⟨z,hn 0,?_⟩
  intro y hy
  have hlim : Tendsto (fun n : ℕ => a y + 1 / ((n:ℝ)+1)) atTop (𝓝 (a y)) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (a y)
  apply ge_of_tendsto hlim
  filter_upwards with n
  exact (hn (n+1)).value.trans (hval n (u n) y ((hn n).trans hy))

#print axioms minimum

end
end VortexM2.Descent
