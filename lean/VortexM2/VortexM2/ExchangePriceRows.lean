import VortexM2.ExchangePricePoly

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem price1 : priceCheck 1 = true := by decide +kernel
theorem price2 : priceCheck 2 = true := by decide +kernel
theorem price3 : priceCheck 3 = true := by decide +kernel
theorem price4 : priceCheck 4 = true := by decide +kernel
theorem price5 : priceCheck 5 = true := by decide +kernel
theorem price6 : priceCheck 6 = true := by decide +kernel
theorem price7 : priceCheck 7 = true := by decide +kernel
theorem price8 : priceCheck 8 = true := by decide +kernel
theorem price9 : priceCheck 9 = true := by decide +kernel
theorem price10 : priceCheck 10 = true := by decide +kernel
theorem price11 : priceCheck 11 = true := by decide +kernel

theorem price_checked (i : Dozen.Id) : priceCheck i = true := by
  fin_cases i
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
  · exact price8
  · exact price9
  · exact price10
  · exact price11

end
end VortexM2.Exchange
