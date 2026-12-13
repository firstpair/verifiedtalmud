import VerifiedTalmud.Catalog

namespace Talmud.VowInterpreter
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:8:7.
MODELING: Use the case before Johanan as evidence against requiring direct comprehension. Assume the only alternatives here are direct conversation and interpretation. -/

def route (p : Person) (understood : Prop) (translator : Prop) (heard : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (heard → understood ∨ translator)

def direct (understood : Prop) (heard : Prop) := heard → understood

theorem counterexample (understood : Prop) (translator : Prop) (heard : Prop) : route «rabbi-yochanan-b-napacha» understood translator heard ∧ ¬direct understood heard ↔ heard ∧ ¬understood ∧ translator := by
  unfold route direct at *
  grind

theorem noInterpreter (understood : Prop) (translator : Prop) (heard : Prop) : ¬translator → (route «rabbi-yochanan-b-napacha» understood translator heard ↔ direct understood heard) := by
  unfold route direct at *
  grind

end Talmud.VowInterpreter
