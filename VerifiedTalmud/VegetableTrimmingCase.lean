import VerifiedTalmud.Catalog

namespace Talmud.VegetableTrimmingCase
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:5.
MODELING: Use Abbahu's report of Yohanan on vegetable trimmings. Compare Dosa's permission and the restricted opposition. Leave Abun's question open. -/

def dosa (p : Person) (permit : Prop) := p=«rabbi-dosa» ∧ permit

def others (p : Person) (gardener : Prop) (permit : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (permit ↔ ¬gardener)

theorem commonPermission (gardener : Prop) (permit : Prop) : dosa «rabbi-dosa» permit ∧ others «rabbi-yochanan-b-napacha» gardener permit ↔ permit ∧ ¬gardener := by
  unfold dosa others at *
  grind

theorem professionalSource (gardener : Prop) (permit : Prop) : ¬(dosa «rabbi-dosa» permit ↔ others «rabbi-yochanan-b-napacha» gardener permit) ↔ gardener := by
  unfold dosa others at *
  grind

end Talmud.VegetableTrimmingCase
