import VerifiedTalmud.Catalog

namespace Talmud.HumanOpponent
open Catalog

/- SOURCE: Megillah 11a:7.
MODELING: Take Nahman bar Yitzhak’s homiletic restriction as a necessary filter on a proposed referent. The restriction alone need not identify a particular person. -/

def reading (p : Person) (person : Prop) (king : Prop) (candidate : Prop) := p=«rav-nahman-b-yitzhak» ∧ (candidate → person ∧ ¬king)

theorem contrast (person : Prop) (king : Prop) (candidate : Prop) : person → king → (reading «rav-nahman-b-yitzhak» person king candidate ↔ ¬candidate) := by
  unfold reading at *
  grind

theorem nonuniqueness  : reading «rav-nahman-b-yitzhak» True False True ∧ reading «rav-nahman-b-yitzhak» True False False := by
  unfold reading at *
  grind

end Talmud.HumanOpponent
