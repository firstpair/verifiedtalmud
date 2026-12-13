import VerifiedTalmud.Catalog

namespace Talmud.ProphecyAndChange
open Catalog

/- SOURCE: Berakhot 34b:19–20.
MODELING: Test the clash by assuming a predicted change actually concerns the era to which it is assigned. Shmuel limits differences from this world to political subjection. Do not identify every prophecy with a change. -/

def scope (p : Person) (prophecy : Prop) (messianic : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (prophecy → messianic)

def limit (p : Person) (messianic : Prop) (change : Prop) (political : Prop) := p=«shmuel-(amora)» ∧ (messianic ∧ change → political)

theorem requiredWitness (prophecy : Prop) (messianic : Prop) (change : Prop) (political : Prop) : scope «rabbi-yochanan-b-napacha» prophecy messianic → limit «shmuel-(amora)» messianic change political → prophecy → ¬political → ¬change := by
  unfold scope limit at *
  grind

theorem whereTheClashLies (prophecy : Prop) (messianic : Prop) (change : Prop) (political : Prop) : prophecy → change → ¬political → (scope «rabbi-yochanan-b-napacha» prophecy messianic ↔ ¬limit «shmuel-(amora)» messianic change political) := by
  unfold scope limit at *
  grind

end Talmud.ProphecyAndChange
