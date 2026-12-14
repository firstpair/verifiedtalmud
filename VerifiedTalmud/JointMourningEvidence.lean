import VerifiedTalmud.Catalog

namespace Talmud.JointMourningEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:7:7.
MODELING: Isolate the explanatory limits of the cited occasion of David’s mourning. Treat Saul’s leadership, the chief judge and bad news as three possible triggers for tearing, holding other causes aside. -/

def allReasons (actor subject : Person) (l j n t : Prop) := actor=«king-david» ∧ subject=«king-saul» ∧ (t ↔ l ∨ j ∨ n)

def onlyLeader (leader : Prop) (torn : Prop) := torn ↔ leader

theorem multipleGrounds (leader : Prop) (judge : Prop) (news : Prop) (torn : Prop) : allReasons «king-david» «king-saul» leader judge news torn → (onlyLeader leader torn ↔ leader ∨ (¬judge ∧ ¬news)) := by
  unfold allReasons onlyLeader at *
  grind

theorem evidenceLimitation  : allReasons «king-david» «king-saul» True True True True ∧ onlyLeader True True ∧ allReasons «king-david» «king-saul» False True True True ∧ ¬onlyLeader False True := by
  unfold allReasons onlyLeader at *
  grind

end Talmud.JointMourningEvidence
