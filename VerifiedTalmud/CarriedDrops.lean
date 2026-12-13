import VerifiedTalmud.Catalog

namespace Talmud.CarriedDrops
open Catalog

/- SOURCE: Shabbat 141a:8–9.
MODELING: Yehuda discusses water remaining on the body while traveling in a karmelit. Distinguish indirect displacement on entry. Count whole cubits and test this ground alone. -/

def risk (p : Person) (carried : Prop) (distance : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (carried ∧ 4≤distance)

theorem criterion (carried : Prop) (distance : Nat) : ¬risk «rav-yehudah-b-yechezkel» carried distance ∧ risk «rav-yehudah-b-yechezkel» carried (distance+1) ↔ carried ∧ distance=3 := by
  unfold risk at *
  grind

theorem consequence (carried : Prop) (distance : Nat) : ¬risk «rav-yehudah-b-yechezkel» carried (distance+4) ↔ ¬carried := by
  unfold risk at *
  grind

end Talmud.CarriedDrops
