import VerifiedTalmud.Catalog
/-! 9a:1–6. Distinguish the initial reading through Yose, the subsequent explanation through Shimon and the argument attributed to Meir’s principle plus the bar on release. Compare only the effect on naziriteship, excluding other possible obligations. -/
namespace Talmud.FigDeclaration
open Catalog

def effective (p : Person) (ordinary opening release : Prop) :=
  p = «rabbi-meir» ∧ ¬release ∨ p = «rabbi-yose-b-chalafta» ∧ ¬opening ∨ p = «shimon-bar-yochai» ∧ ordinary
theorem distinguish (n o r : Prop) :
    (effective «rabbi-yose-b-chalafta» n o r ↔ effective «shimon-bar-yochai» n o r) ↔ (¬o ↔ n) := by
  simp [effective,show «rabbi-yose-b-chalafta» ≠ «rabbi-meir» by decide,show «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» by decide,
    show «shimon-bar-yochai» ≠ «rabbi-meir» by decide,show «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» by decide]
theorem stated : effective «rabbi-meir» False True False ∧ ¬effective «rabbi-yose-b-chalafta» False True False ∧
    ¬effective «shimon-bar-yochai» False True False := by unfold effective; decide
theorem releaseMatters (n o r : Prop) (h : effective «rabbi-meir» n o r) : ¬r := by
  simpa [effective,show «rabbi-meir» ≠ «rabbi-yose-b-chalafta» by decide,show «rabbi-meir» ≠ «shimon-bar-yochai» by decide] using h

end Talmud.FigDeclaration
