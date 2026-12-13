import VerifiedTalmud.Catalog

namespace Talmud.GraveCombination
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:2:10.
MODELING: For the named remains, compare an intactness-only test with Shimon’s reported grave combination in the disconnected case. No ruling on other remains. -/

def combined (p : Person) (intact : Prop) (grave : Prop) (separated : Prop) := p=«shimon-bar-yochai» ∧ (intact ∨ grave ∧ separated)

theorem addedReach (intact : Prop) (grave : Prop) (separated : Prop) : combined «shimon-bar-yochai» intact grave separated ∧ ¬intact ↔ grave ∧ separated ∧ ¬intact := by
  unfold combined at *
  grind

theorem decisiveCondition (intact : Prop) (grave : Prop) (separated : Prop) : separated → ¬intact → (combined «shimon-bar-yochai» intact grave separated ↔ grave) := by
  unfold combined at *
  grind

end Talmud.GraveCombination
