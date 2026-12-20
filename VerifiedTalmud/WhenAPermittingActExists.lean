import VerifiedTalmud.Catalog
/-! 10a:8, 10a:9. The coordinates concern piggul, leftover and impurity respectively, abstracting from the separate facts needed for an actual violation. Vessel sanctification alone does not open them on this branch. With no separate permitting rite the vessel sets the threshold for the last two categories alone. Having different results across categories characterizes exactly this branch after sanctification. -/
namespace Talmud.WhenAPermittingActExists
open Catalog

def paragraph8 : List String := ["זה", "הכלל", "כל", "שיש", "לו", "מתירין", "אין", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "עד", "שיקריבו", "מתירין"]
def paragraph9 : List String := ["וכל", "שאין", "לו", "מתירין", "כיון", "שקידש", "בכלי", "חייבין", "עליו", "משום", "נותר", "וטמא", "ופיגול", "אין", "בה:"]
def words : List String := paragraph8 ++ paragraph9

def threshold (hasRite offered vessel : Bool) := if hasRite then offered else vessel
def exposure (hasRite offered vessel : Bool) :=
  let other := threshold hasRite offered vessel
  (hasRite && other, other, other)

theorem withAct (o v : Bool) :
    ((words.drop 2).take 14 = ["כל", "שיש", "לו", "מתירין", "אין", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא", "עד", "שיקריבו", "מתירין"]) ∧
    (exposure true o v = (o,o,o) ∧ (exposure true o v = (true,true,true) ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> decide

theorem withoutAct (h o v : Bool) :
    ((words.drop 16).take 7 = ["וכל", "שאין", "לו", "מתירין", "כיון", "שקידש", "בכלי"] ∧
     (words.drop 28).take 3 = ["ופיגול", "אין", "בה:"]) ∧
    ((exposure h o v = (false,true,true) ↔ h = false ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> cases v <;> decide

end Talmud.WhenAPermittingActExists
