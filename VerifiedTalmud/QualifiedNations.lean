import VerifiedTalmud.Catalog

namespace Talmud.QualifiedNations
open Catalog

/- SOURCE: Sanhedrin 105a:10–11.
MODELING: Compare the broad and restrictive readings of the psalm for the nations only. The broad scope is the Gemara’s reading of Eliezer as glossed in English. -/

def broad (p : Person) (amongNations : Prop) := p=Person.eliezer ∧ amongNations

def restricted (p : Person) (amongNations : Prop) (forgets : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ amongNations ∧ forgets

theorem difference (amongNations : Prop) (forgets : Prop) : broad Person.eliezer amongNations ∧ ¬restricted «rabbi-yehoshua-b-hananyah» amongNations forgets ↔ amongNations ∧ ¬forgets := by
  unfold broad restricted at *
  grind

theorem noConverse (amongNations : Prop) (forgets : Prop) : restricted «rabbi-yehoshua-b-hananyah» amongNations forgets → broad Person.eliezer amongNations := by
  unfold broad restricted at *
  grind

end Talmud.QualifiedNations
