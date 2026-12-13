import VerifiedTalmud.Catalog

namespace Talmud.ChildhoodAcquisition
open Catalog

/- SOURCE: Gittin 64b:9–10.
MODELING: Compare the account reported by Yehuda with Shmuel as interpreted by Hisda for children meeting one of the described tests. The higher flag marks demonstrated delayed return. -/

def childhoodAcquisition (p : Person) (higher : Prop) (own : Prop) :=
 (p=«rav-yehudah-b-yechezkel» ∧ (higher ∨ own)) ∨ (p=«shmuel-(amora)» ∧ (own))

theorem contrast (higher : Prop) (own : Prop) : childhoodAcquisition «rav-yehudah-b-yechezkel» higher own ∧ ¬childhoodAcquisition «shmuel-(amora)» higher own ↔ higher ∧ ¬own := by
  have ne : «rav-yehudah-b-yechezkel» ≠ «shmuel-(amora)» := by decide
  unfold childhoodAcquisition; grind

theorem intersection (higher : Prop) (own : Prop) : childhoodAcquisition «rav-yehudah-b-yechezkel» higher own ∧ childhoodAcquisition «shmuel-(amora)» higher own ↔ own := by
  have ne : «rav-yehudah-b-yechezkel» ≠ «shmuel-(amora)» := by decide
  unfold childhoodAcquisition; grind

end Talmud.ChildhoodAcquisition
