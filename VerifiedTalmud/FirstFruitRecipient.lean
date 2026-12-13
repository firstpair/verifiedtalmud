import VerifiedTalmud.Catalog

namespace Talmud.FirstFruitRecipient
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:4:18.
MODELING: Judah’s restriction treated as necessary qualifications for the transfer described here. -/

def condition (p : Person) (gives : Prop) (fellow : Prop) (favor : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (gives → fellow ∧ favor)

theorem singleRequirement (gives : Prop) (fellow : Prop) (favor : Prop) : (gives → fellow) ∧ ¬condition «rabbi-yehudah-b-ilai» gives fellow favor ↔ gives ∧ fellow ∧ ¬favor := by
  unfold condition at *
  grind

theorem noAutomaticDuty (fellow : Prop) (favor : Prop) : fellow → favor → condition «rabbi-yehudah-b-ilai» False fellow favor ∧ condition «rabbi-yehudah-b-ilai» True fellow favor := by
  unfold condition at *
  grind

end Talmud.FirstFruitRecipient
