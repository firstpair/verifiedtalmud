import VerifiedTalmud.Catalog

namespace Talmud.ZimmunEvidence
open Catalog

/- SOURCE: Berakhot 47b:21.
MODELING: Compare Yohanan's admission of a developing minor with the explicit binary test, leaving their relationship open at the unfinished objection. -/

def admit (p : Person) (mature : Prop) (included : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (mature → included)

def test (sign : Prop) (included : Prop) := sign ↔ included

theorem potentialConflict (mature : Prop) (sign : Prop) (included : Prop) : test sign included → (admit «rabbi-yochanan-b-napacha» mature included ↔ (mature → sign)) := by
  unfold admit test at *
  grind

theorem insufficientAdmission (mature : Prop) : ¬mature → (admit «rabbi-yochanan-b-napacha» mature False ∧ admit «rabbi-yochanan-b-napacha» mature True) := by
  unfold admit at *
  grind

end Talmud.ZimmunEvidence
