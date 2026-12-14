import VerifiedTalmud.Catalog

namespace Talmud.LaundryEvidence
open Catalog

/- SOURCE: Moed Katan 18b:1–3.
MODELING: Distinguish Abaye’s reply on materials from his evidentiary objection. The two permitted classes may overlap. Observing the washing is no proof of approval by itself. -/

def scope (p : Person) (listed : Prop) (linen : Prop) := p=abaye ∧ (listed ∨ linen)

def narrow (listed : Prop) := listed

def exampleTest (observed : Prop) (approved : Prop) := observed → approved

theorem extension (listed : Prop) (linen : Prop) : scope abaye listed linen ∧ ¬narrow listed ↔ linen ∧ ¬listed := by
  unfold scope narrow at *
  grind

theorem observationAndWarrant (listed : Prop) (linen : Prop) (observed : Prop) (approved : Prop) : scope abaye listed linen → observed → ¬approved → ¬exampleTest observed approved ∧ (listed ∨ linen) := by
  unfold scope exampleTest at *
  grind

end Talmud.LaundryEvidence
