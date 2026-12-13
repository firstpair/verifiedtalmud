import VerifiedTalmud.Catalog

namespace Talmud.SandalTransfer
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 12:2:4.
MODELING: Judah’s inner versus outer distinction for the isolated break and the final conditional transfer to Sabbath use. Leave the reported practical disagreement open. -/

def distinction (p : Person) (inner : Prop) (susceptible : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (susceptible ↔ inner)

def bridge (susceptible : Prop) (permitted : Prop) := permitted ↔ susceptible

theorem practicalConsequence (inner : Prop) (susceptible : Prop) (permitted : Prop) : distinction «rabbi-yehudah-b-ilai» inner susceptible → bridge susceptible permitted → (permitted ↔ inner) := by
  unfold distinction bridge at *
  grind

theorem failureLocatesDisagreement (inner : Prop) (susceptible : Prop) (permitted : Prop) : distinction «rabbi-yehudah-b-ilai» inner susceptible → (¬bridge susceptible permitted ↔ (permitted ↔ ¬inner)) := by
  unfold distinction bridge at *
  grind

end Talmud.SandalTransfer
