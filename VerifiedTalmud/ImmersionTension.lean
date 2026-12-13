import VerifiedTalmud.Catalog

namespace Talmud.ImmersionTension
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:7.
MODELING: Mana answers a contrast between two immersion rulings by distinguishing loose and tight fittings. Test a uniform dependence on looseness against the reports. -/

def reports (firstPermitted : Prop) (secondPermitted : Prop) := firstPermitted ∧ ¬secondPermitted

def uniform (firstLoose : Prop) (secondLoose : Prop) (firstPermitted : Prop) (secondPermitted : Prop) := (firstPermitted ↔ firstLoose) ∧ (secondPermitted ↔ secondLoose)

theorem reconstruction (firstLoose : Prop) (secondLoose : Prop) (firstPermitted : Prop) (secondPermitted : Prop) : uniform firstLoose secondLoose firstPermitted secondPermitted → (reports firstPermitted secondPermitted ↔ firstLoose ∧ ¬secondLoose) := by
  unfold reports uniform at *
  grind

theorem uniformityCost (firstLoose : Prop) (secondLoose : Prop) (firstPermitted : Prop) (secondPermitted : Prop) : reports firstPermitted secondPermitted → (firstLoose ↔ secondLoose) → ((firstPermitted ↔ firstLoose) ↔ ¬(secondPermitted ↔ secondLoose)) := by
  unfold reports at *
  grind

end Talmud.ImmersionTension
