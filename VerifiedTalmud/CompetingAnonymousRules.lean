import VerifiedTalmud.Catalog

namespace Talmud.CompetingAnonymousRules
open Catalog

/- SOURCE: Sanhedrin 34b:13–15.
MODELING: Two proposed grounds for Rabbi Yohanan to prefer the civil-judgment teaching over the competing anonymous restriction. Treat either ground as sufficient within this account. -/

def preference (p : Person) (strictAnon : Prop) (civilAnon : Prop) (majority : Prop) (direct : Prop) := p=«rabbi-yochanan-b-napacha» ∧ strictAnon ∧ civilAnon ∧ (majority ∨ direct)

def alone (strictAnon : Prop) (civilAnon : Prop) := civilAnon ∧ ¬strictAnon

theorem needForAPreference (strictAnon : Prop) (civilAnon : Prop) (majority : Prop) (direct : Prop) : strictAnon → civilAnon → ¬majority → (preference «rabbi-yochanan-b-napacha» strictAnon civilAnon majority direct ↔ direct) := by
  unfold preference at *
  grind

theorem completeFailure (strictAnon : Prop) (civilAnon : Prop) (majority : Prop) (direct : Prop) : civilAnon → (¬preference «rabbi-yochanan-b-napacha» strictAnon civilAnon majority direct ∧ ¬alone strictAnon civilAnon ↔ strictAnon ∧ ¬majority ∧ ¬direct) := by
  unfold preference alone at *
  grind

end Talmud.CompetingAnonymousRules
