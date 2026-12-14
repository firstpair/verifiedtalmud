import VerifiedTalmud.Catalog
/-! 32a:6–7. Number the occasions. The text obligates even four and five times. The flags mark an owner who refuses to help and an owner who is old or sick. -/
namespace Talmud.UnloadAndLoadRepeated
open Catalog

def paragraph6 : List String := ["פרק", "וטען", "פרק", "וטען", "אפילו", "ארבעה", "וחמשה", "פעמים", "חייב", "שנאמר", "(שמות", "כג,", "ה)", "עזב", "תעזב"]
def paragraph7 : List String := ["הלך", "וישב", "לו", "ואמר", "הואיל", "ועליך", "מצוה", "אם", "רצונך", "לפרוק", "פרוק", "פטור", "שנאמר", "עמו", "אם", "היה", "זקן", "או", "חולה", "חייב"]

def words : List String := paragraph6 ++ paragraph7
abbrev exempt (ownerSitsOut oldOrSick : Bool) := ownerSitsOut && !oldOrSick

theorem textualCase (n : Nat) :
    ((words.drop 4).take 5 = ["אפילו", "ארבעה", "וחמשה", "פעמים", "חייב"]) ∧
    (n = 5 → 4 ≤ n ∧ 1 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    ((words.drop 22).take 5 = ["אם", "רצונך", "לפרוק", "פרוק", "פטור"] ∧
     (words.drop 29).take 6 = ["אם", "היה", "זקן", "או", "חולה", "חייב"]) ∧
    (exempt true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.UnloadAndLoadRepeated
