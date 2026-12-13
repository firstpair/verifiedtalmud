import VerifiedTalmud.Catalog

namespace Talmud.FourthHourShade
open Catalog

/- SOURCE: Berakhot 27a:12.
MODELING: Use Aha bar Jacob's identifying conjunction for the hour in the verse, not a physical law. -/

def clock (p : Person) (hour : Nat) (hot : Prop) (cool : Prop) := p=«rav-aha-b-yaakov» ∧ (hot ∧ cool ↔ hour=4)

theorem insufficientEvidence (hour : Nat) (hot : Prop) (cool : Prop) : clock «rav-aha-b-yaakov» hour hot cool → hour≠4 → hot → ¬cool := by
  unfold clock at *
  grind

theorem uniqueness (hour : Nat) (hot : Prop) (cool : Prop) : clock «rav-aha-b-yaakov» hour hot cool → hot → cool → ∀ n : Nat, clock «rav-aha-b-yaakov» n True True → n=hour := by
  unfold clock at *
  grind

end Talmud.FourthHourShade
