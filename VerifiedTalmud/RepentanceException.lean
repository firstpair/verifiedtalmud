import VerifiedTalmud.Catalog

namespace Talmud.RepentanceException
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:7:3.
MODELING: Compare the first reading of Rabbi’s exceptions with Yohanan’s report that repentance is necessary. Special marks any of the three named categories. Restrict to the Day of Atonement. -/

def initial (p : Person) (special : Prop) (repents : Prop) (atoned : Prop) := p=rabi ∧ (atoned ↔ ¬special ∨ repents)

def condition (p : Person) (repents : Prop) (atoned : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (atoned → repents)

theorem faultLine (special : Prop) (repents : Prop) (atoned : Prop) : initial rabi special repents atoned → (¬condition «rabbi-yochanan-b-napacha» repents atoned ↔ ¬special ∧ ¬repents) := by
  unfold initial condition at *
  grind

theorem limitsOfAgreement (special : Prop) (repents : Prop) (atoned : Prop) : special → initial rabi special repents atoned → condition «rabbi-yochanan-b-napacha» repents atoned ∧ condition «rabbi-yochanan-b-napacha» True False ∧ ¬initial rabi special True False := by
  unfold initial condition at *
  grind

end Talmud.RepentanceException
