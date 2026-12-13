import VerifiedTalmud.Catalog

namespace Talmud.AaronRecipient
open Catalog

/- SOURCE: Sanhedrin 90b:2–3.
MODELING: Distinguish personal receipt after the entry into the land from the school’s alternative use of Aaron as a model. Personal receipt assumes a return to life. -/

def literal (p : Person) (personal : Prop) (returns : Prop) := p=«aaron» ∧ personal ∧ (personal → returns)

def exampleRule (p : Person) (faithful : Prop) := p=«aaron» ∧ faithful

theorem literalConsequence (personal : Prop) (returns : Prop) : literal «aaron» personal returns → returns := by
  unfold literal at *
  grind

theorem alternativeWitness  : exampleRule «aaron» True ∧ ¬literal «aaron» False False := by
  unfold literal exampleRule at *
  grind

end Talmud.AaronRecipient
