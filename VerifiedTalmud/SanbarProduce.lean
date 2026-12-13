import VerifiedTalmud.Catalog

namespace Talmud.SanbarProduce
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:9:7.
MODELING: Apply the trust rule conditionally to Levi’s young seller without inferring his legal status from the narrative. Compare the separate expert rule without identifying expertise with trust. -/

def trustRoute (p : Person) (servant : Prop) (trusted : Prop) := p=«levi-of-sanbar» ∧ servant ∧ trusted

def expertRoute (p : Person) (servant : Prop) (expert : Prop) := p=«rabbi-yochanan-b-napacha» ∧ servant ∧ expert

theorem onlyTrust (servant : Prop) (trusted : Prop) (expert : Prop) : trustRoute «levi-of-sanbar» servant trusted ∧ ¬expertRoute «rabbi-yochanan-b-napacha» servant expert ↔ servant ∧ trusted ∧ ¬expert := by
  unfold trustRoute expertRoute at *
  grind

theorem twoRoutes (servant : Prop) (trusted : Prop) (expert : Prop) : servant → ((trustRoute «levi-of-sanbar» servant trusted ↔ expertRoute «rabbi-yochanan-b-napacha» servant expert) ↔ (trusted ↔ expert)) := by
  unfold trustRoute expertRoute at *
  grind

end Talmud.SanbarProduce
