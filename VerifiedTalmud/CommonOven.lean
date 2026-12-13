import VerifiedTalmud.Catalog

namespace Talmud.CommonOven
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 10:2:6.
MODELING: Compare Rav’s reported prohibition with the objection based on possible confusion, assuming that rationale transfers and is exhaustive. -/

def report (p : Person) (prohibited : Prop) := p=rav ∧ prohibited

def objection (risk : Prop) (prohibited : Prop) := prohibited ↔ risk

theorem conditionalObjection (risk : Prop) (prohibited : Prop) : report rav prohibited → (¬objection risk prohibited ↔ ¬risk) := by
  unfold report objection at *
  grind

theorem neededExclusivity (risk : Prop) (prohibited : Prop) : report rav prohibited → ¬risk → (risk → prohibited) ∧ ¬objection risk prohibited := by
  unfold report objection at *
  grind

end Talmud.CommonOven
