import VerifiedTalmud.Catalog

namespace Talmud.MosesNecessaryTraits
open Catalog

/- SOURCE: Nedarim 38a:7–9.
MODELING: Yohanan gives four necessary qualities. Treat height as a possible explanation for erecting the tent and leave it independent of strength, as in the objection. The tablet argument is distinct evidence. No converse is asserted. -/

def conditions (p : Person) (presence : Prop) (strong : Prop) (wealthy : Prop) (wise : Prop) (humble : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (presence → strong ∧ wealthy ∧ wise ∧ humble)

def tentOnly (presence : Prop) (wealthy : Prop) (wise : Prop) (humble : Prop) (tall : Prop) := presence → tall ∧ wealthy ∧ wise ∧ humble

theorem limitOfTheTentEvidence (presence : Prop) (strong : Prop) (wealthy : Prop) (wise : Prop) (humble : Prop) (tall : Prop) : tentOnly presence wealthy wise humble tall → (¬conditions «rabbi-yochanan-b-napacha» presence strong wealthy wise humble ↔ presence ∧ ¬strong) := by
  unfold conditions tentOnly at *
  grind

theorem noSufficientSign (strong : Prop) (wealthy : Prop) (wise : Prop) (humble : Prop) : strong ∧ wealthy ∧ wise ∧ humble → conditions «rabbi-yochanan-b-napacha» True strong wealthy wise humble ∧ conditions «rabbi-yochanan-b-napacha» False strong wealthy wise humble := by
  unfold conditions at *
  grind

end Talmud.MosesNecessaryTraits
