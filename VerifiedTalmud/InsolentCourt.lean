import VerifiedTalmud.Catalog

namespace Talmud.InsolentCourt
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:1:10.
MODELING: Compare validity and propriety for an ordinary two-member decision, excluding special acceptance. Invalidity does not by itself assert an independent procedural censure. -/

def standing (p : Person) (effective : Prop) (approved : Prop) := p=«shmuel-(amora)» ∧ effective ∧ ¬approved

def invalid (p : Person) (effective : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬effective

theorem approvalDistinction (effective : Prop) (approved : Prop) : standing «shmuel-(amora)» effective approved → ¬(effective → approved) := by
  unfold standing at *
  grind

theorem disputedOutcome (effective : Prop) (approved : Prop) : ¬approved → (standing «shmuel-(amora)» effective approved ↔ ¬invalid «rabbi-yochanan-b-napacha» effective) := by
  unfold standing invalid at *
  grind

end Talmud.InsolentCourt
