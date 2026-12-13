import VerifiedTalmud.Catalog

namespace Talmud.BuyerChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:3:1–2.
MODELING: Model the two identifications of the protester as candidate triggers, not mutually exclusive legal rulings. Leave the later debate over defects aside. -/

def protest (p : Person) (husband _buyers : Prop) := p=«rav-chisda» ∧ husband
def alternate (buyers risk : Prop) := buyers ∧ risk

theorem agree (h b : Prop) : (protest «rav-chisda» h b ↔ alternate b False) ↔ ¬h := by
  unfold protest alternate at *
  grind

theorem all (h b : Prop) : (∀ r, protest «rav-chisda» h b ↔ alternate b r) ↔ ¬h ∧ ¬b := by
  unfold protest alternate at *
  constructor
  · intro h; have a := h True; have z := h False; grind
  · grind

end Talmud.BuyerChallenge
