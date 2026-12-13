import VerifiedTalmud.Catalog

namespace Talmud.WaivedCondition
open Catalog

/- SOURCE: Gittin 74b:7–11.
MODELING: Compare Yohanan's rejection of a naked waiver in the divorce case with the benefit-directed vow in the reply. Treat actual payment as fulfillment and the purpose of the vow as dispensable when no longer needed. -/

def divorce (p : Person) (paid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ paid

def benefit (paid : Prop) (waived : Prop) (needed : Prop) := paid ∨ (waived ∧ ¬needed)

theorem effectiveWaiverGap (paid : Prop) (waived : Prop) (needed : Prop) : benefit paid waived needed ∧ ¬divorce «rabbi-yochanan-b-napacha» paid ↔ waived ∧ ¬paid ∧ ¬needed := by
  unfold divorce benefit at *
  grind

theorem continuedNeed (paid : Prop) (waived : Prop) (needed : Prop) : needed → (divorce «rabbi-yochanan-b-napacha» paid ↔ benefit paid waived needed) := by
  unfold divorce benefit at *
  grind

end Talmud.WaivedCondition
