import VerifiedTalmud.Catalog

namespace Talmud.MishapInference
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 8:4:4.
MODELING: Use the stated explanation for Rabban Yohanan ben Zakkai’s rescission. Assume the risk invoked presupposes effective sanctification. Keep permission separate. -/

def prevention (p : Person) (rescinded : Prop) (risk : Prop) (permitted : Prop) := p=«rabban-yochanan-b-zakkai» ∧ (rescinded → risk ∧ ¬permitted)

def basis (risk : Prop) (effective : Prop) := risk → effective

theorem effectDespiteRestriction (rescinded : Prop) (risk : Prop) (effective : Prop) (permitted : Prop) : prevention «rabban-yochanan-b-zakkai» rescinded risk permitted → basis risk effective → rescinded → effective ∧ ¬permitted := by
  unfold prevention basis at *
  grind

theorem missingBridge (rescinded : Prop) (risk : Prop) (effective : Prop) (permitted : Prop) : prevention «rabban-yochanan-b-zakkai» rescinded risk permitted → rescinded → ¬effective → ¬basis risk effective := by
  unfold prevention basis at *
  grind

end Talmud.MishapInference
