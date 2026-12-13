import VerifiedTalmud.Catalog

namespace Talmud.InitialPermission
open Catalog

/- SOURCE: Berakhot 15a:19–21.
MODELING: Test the provisional attribution of terumah separation by a speaking but nonhearing person. Initial permission entails retrospective validity. -/

def judah (p : Person) (initial : Prop) (valid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ valid ∧ ¬initial

def yose (p : Person) (valid : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬valid

theorem blockedAssignment (initial : Prop) (valid : Prop) : (initial → valid) → initial → ¬(judah «rabbi-yehudah-b-ilai» initial valid ∨ yose «rabbi-yose-b-chalafta» valid) := by
  unfold judah yose at *
  grind

theorem retrospectiveIssue (initial : Prop) (valid : Prop) : ¬initial → (judah «rabbi-yehudah-b-ilai» initial valid ↔ ¬yose «rabbi-yose-b-chalafta» valid) ∧ (judah «rabbi-yehudah-b-ilai» initial valid ↔ valid) := by
  unfold judah yose at *
  grind

end Talmud.InitialPermission
