import VerifiedTalmud.Catalog

namespace Talmud.ShezuriScopeReading
open Catalog

/- SOURCE: Menachot 30b:6.
MODELING: Ulla’s transmitted generalization about Shimon Shezuri. Compare two candidate teachings without deciding which later example prompted the report. -/

def single (here : Prop) (followHere : Prop) := here → followHere

def general (p : Person) (here : Prop) (elsewhere : Prop) (followHere : Prop) (followThere : Prop) := p=«rabbi-shimon-shezuri» ∧ (here → followHere) ∧ (elsewhere → followThere)

theorem localAgreement (here : Prop) (elsewhere : Prop) (followHere : Prop) (followThere : Prop) : here → followHere → (¬general «rabbi-shimon-shezuri» here elsewhere followHere followThere ↔ elsewhere ∧ ¬followThere) := by
  unfold general at *
  grind

theorem difference (here : Prop) (elsewhere : Prop) (followHere : Prop) (followThere : Prop) : single here followHere ∧ ¬general «rabbi-shimon-shezuri» here elsewhere followHere followThere ↔ single here followHere ∧ elsewhere ∧ ¬followThere := by
  unfold single general at *
  grind

end Talmud.ShezuriScopeReading
