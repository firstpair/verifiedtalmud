import VerifiedTalmud.Catalog

namespace Talmud.BeforeFair
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:4:3.
MODELING: Distinguish Johanan’s initial report from its confirmed restriction to merchandise assembled beforehand. No converse permission implied. -/

def broad (p : Person) (exchange : Prop) (prohibited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (exchange → prohibited)

def restricted (p : Person) (exchange : Prop) (early : Prop) (prohibited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (exchange ∧ early → prohibited)

theorem narrowAnswer (exchange : Prop) (early : Prop) (prohibited : Prop) : restricted «rabbi-yochanan-b-napacha» exchange early prohibited ∧ ¬broad «rabbi-yochanan-b-napacha» exchange prohibited ↔ exchange ∧ ¬early ∧ ¬prohibited := by
  unfold broad restricted at *
  grind

theorem undecidedBranch (early : Prop) : ¬early → restricted «rabbi-yochanan-b-napacha» True early True ∧ restricted «rabbi-yochanan-b-napacha» True early False := by
  unfold restricted at *
  grind

end Talmud.BeforeFair
