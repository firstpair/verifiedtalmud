import VerifiedTalmud.Catalog

namespace Talmud.MaternalInheritance
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:2:8.
MODELING: Reconstruct Johanan’s reply in the heave betrothal case. Inheritance removes the objection from the groom’s status without guaranteeing validity on other grounds. -/

def challenge (israel : Prop) (valid : Prop) := israel ∧ valid

def reply (p : Person) (israel : Prop) (valid : Prop) (inherited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (israel ∧ valid → inherited)

theorem residualObjection (israel : Prop) (valid : Prop) (inherited : Prop) : challenge israel valid ∧ ¬reply «rabbi-yochanan-b-napacha» israel valid inherited ↔ israel ∧ valid ∧ ¬inherited := by
  unfold challenge reply at *
  grind

theorem conditionalExclusion (israel : Prop) (valid : Prop) (inherited : Prop) : reply «rabbi-yochanan-b-napacha» israel valid inherited → ¬inherited → valid → ¬israel := by
  unfold reply at *
  grind

end Talmud.MaternalInheritance
