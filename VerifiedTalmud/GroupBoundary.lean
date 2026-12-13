import VerifiedTalmud.Catalog

namespace Talmud.GroupBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:13:2.
MODELING: Use Yudan’s explicit extension to departure from the group and Mana’s proposed inference to the house. Assume a group is contained in the house. -/

def beyond (p : Person) (outsideHouse outsideGroup : Prop) := p=«rabbi-yudan» ∧ (outsideHouse ∨ outsideGroup)

theorem gap (h g : Prop) : beyond «rabbi-yudan» h g ∧ ¬h ↔ ¬h ∧ g := by
  unfold beyond at *
  grind

theorem contained (h g : Prop) (k : h → g) : beyond «rabbi-yudan» h g ↔ g := by
  unfold beyond at *
  grind

end Talmud.GroupBoundary
