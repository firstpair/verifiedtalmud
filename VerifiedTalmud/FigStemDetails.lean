import VerifiedTalmud.Catalog

namespace Talmud.FigStemDetails
open Catalog

/- SOURCE: Sanhedrin 9b:3–4.
MODELING: Test conflicting details under an expanded examination exemplified by Ben Zakkai's fig stems. Main and detail denote contradictions. Do not assign the sides to the later disputants. -/

def narrow (main : Prop) := ¬main

def expanded (p : Person) (main : Prop) (detail : Prop) := p=«rabban-yochanan-b-zakkai» ∧ ¬main ∧ ¬detail

theorem disputedWitnesses (main : Prop) (detail : Prop) : ¬(narrow main ↔ expanded «rabban-yochanan-b-zakkai» main detail) ↔ detail ∧ ¬main := by
  unfold narrow expanded at *
  grind

theorem decisivenessOfDetail (main : Prop) : main → ∀ b : Prop, ¬expanded «rabban-yochanan-b-zakkai» main b := by
  unfold expanded at *
  grind

end Talmud.FigStemDetails
