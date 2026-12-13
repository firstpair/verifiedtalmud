import VerifiedTalmud.Catalog

namespace Talmud.AgencyQualifications
open Catalog

/- SOURCE: Kiddushin 41b:10–11.
MODELING: Test the comparison of Yannai's covenant prerequisite and the subject qualification inferred from Yohanan's bill case. Do not assume the domains coincide. -/

def yan (p : Person) (agent : Prop) (covenant : Prop) := p=«rabbi-yannai» ∧ (agent → covenant)

def john (p : Person) (agent : Prop) (subject : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (agent → subject)

theorem additionalRestriction (agent : Prop) (covenant : Prop) (subject : Prop) : john «rabbi-yochanan-b-napacha» agent subject ∧ ¬yan «rabbi-yannai» agent covenant ↔ agent ∧ subject ∧ ¬covenant := by
  unfold yan john at *
  grind

theorem redundancyPremise (covenant : Prop) (subject : Prop) : (∀ a : Prop, john «rabbi-yochanan-b-napacha» a subject → yan «rabbi-yannai» a covenant) ↔ (subject → covenant) := by
  unfold john yan
  constructor
  · intro h; have g := h True; grind
  · grind

end Talmud.AgencyQualifications
