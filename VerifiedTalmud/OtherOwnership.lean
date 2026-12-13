import VerifiedTalmud.Catalog

namespace Talmud.OtherOwnership
open Catalog

/- SOURCE: Chullin 40b:7–9.
MODELING: Pappa distinguishes ownership from designation for one's atonement. Test the hypothetical ownership exception to a rule against affecting another’s property. -/

def otherOwnership (p : Person) (owned : Prop) (designated : Prop) (countAsOwn : Prop) := p=«rav-pappa» ∧ (owned ∨ (designated ∧ countAsOwn))

theorem criterion (owned : Prop) (designated : Prop) : otherOwnership «rav-pappa» owned designated True ∧ ¬otherOwnership «rav-pappa» owned designated False ↔ designated ∧ ¬owned := by
  unfold otherOwnership at *
  grind

theorem consequence (owned : Prop) : otherOwnership «rav-pappa» owned True False ↔ otherOwnership «rav-pappa» owned False False := by
  unfold otherOwnership at *
  grind

end Talmud.OtherOwnership
