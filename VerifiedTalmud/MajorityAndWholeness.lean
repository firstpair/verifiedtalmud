import VerifiedTalmud.Catalog

namespace Talmud.MajorityAndWholeness
open Catalog

/- SOURCE: Chullin 11a:13–14.
MODELING: Test Sheshet son of Idi's reasoning. Make explicit the assumed incompatibility of examination with wholeness and the premise that a relevant uncertainty requires examination or majority. -/

def argument (p : Person) (intact : Prop) (examined : Prop) (relevant : Prop) (majority : Prop) := p=«rav-sheshet-b-rav-idi» ∧ (intact → ¬examined) ∧ (relevant → examined ∨ majority)

theorem majorityRequired (intact : Prop) (examined : Prop) (relevant : Prop) (majority : Prop) : argument «rav-sheshet-b-rav-idi» intact examined relevant majority → intact → relevant → majority := by
  unfold argument at *
  grind

theorem roleOfRelevance  : argument «rav-sheshet-b-rav-idi» True False False False ∧ ¬argument «rav-sheshet-b-rav-idi» True False True False := by
  unfold argument at *
  grind

end Talmud.MajorityAndWholeness
