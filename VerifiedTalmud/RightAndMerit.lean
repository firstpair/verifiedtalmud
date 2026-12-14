import VerifiedTalmud.Catalog

namespace Talmud.RightAndMerit
open Catalog

/- SOURCE: Shevuot 44a:2–3.
MODELING: Formalize Yitzhak's inference from the merit attached to returning collateral, distinguishing the act from its credit. Do not settle the objection. -/

def credit (merit : Prop) (returned : Prop) := returned → merit

def premise (acquired : Prop) (merit : Prop) := ¬acquired → ¬merit

theorem ownershipConclusion (acquired : Prop) (merit : Prop) (returned : Prop) : credit merit returned → premise acquired merit → returned → acquired := by
  unfold credit premise at *
  grind

theorem whereDissentEnters (acquired : Prop) (merit : Prop) (returned : Prop) : returned → ¬acquired → (credit merit returned ↔ ¬premise acquired merit) := by
  unfold credit premise at *
  grind

end Talmud.RightAndMerit
