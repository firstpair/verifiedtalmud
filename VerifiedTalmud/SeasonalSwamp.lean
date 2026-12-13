import VerifiedTalmud.Catalog

namespace Talmud.SeasonalSwamp
open Catalog

/- SOURCE: Shabbat 100b:2–3.
MODELING: Restrict to the stated distance and real public passage, including difficult passage. Use the same shallow-water criterion in both seasons. Depth is integral handbreadths. -/

def shallow (depth : Nat) := depth<10

theorem risingWater (depth : Nat) (rise : Nat) : shallow depth → (¬shallow (depth+rise) ↔ 10-depth≤rise) := by
  unfold shallow at *
  grind

theorem oneUnitChange (depth : Nat) : (shallow depth ∧ ¬shallow (depth+1)) ↔ depth=9 := by
  unfold shallow at *
  grind

end Talmud.SeasonalSwamp
