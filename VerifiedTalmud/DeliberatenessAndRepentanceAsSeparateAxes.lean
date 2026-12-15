import VerifiedTalmud.Catalog
/-! 7a:13–14. Compare the broad proposal with a possible restriction on repentance. Both models ignore deliberateness. Keep the two attributes independent while testing the suggested identification. -/
namespace Talmud.DeliberatenessAndRepentanceAsSeparateAxes
open Catalog

def paragraph13 : List String := ["לא", "אם", "אמרת", "בחטאת", "ואשם", "שאין", "מכפרין", "על", "המזיד", "כשוגג", "תאמר", "ביוה\"כ", "שמכפר", "על", "המזיד", "כשוגג", "והואיל", "ומכפר", "על", "המזיד", "כשוגג", "מכפר", "על", "שבין", "ועל", "שאין", "שבין", "ת\"ל", "(ויקרא", "כג,", "כז)", "אך", "חלק"]
def paragraph14 : List String := ["מאי", "שבין", "ושאין", "שבין", "אלימא", "שבין", "שוגג", "לא", "שבין", "מזיד", "הא", "קתני", "לא", "אם", "אמרת", "בחטאת", "ואשם", "כו'"]

def words : List String := paragraph13 ++ paragraph14
abbrev broad (_deliberate _repentant : Bool) := true
abbrev repentantOnly (_deliberate repentant : Bool) := repentant
abbrev inadvertentOnly (deliberate _repentant : Bool) := !deliberate

theorem textualCase (d r : Bool) :
    ((words.drop 16).take 11 = ["והואיל", "ומכפר", "על", "המזיד", "כשוגג", "מכפר", "על", "שבין", "ועל", "שאין", "שבין"] ∧
     (words.drop 31).take 2 = ["אך", "חלק"]) ∧
    (repentantOnly true r = repentantOnly false r ∧ (broad d r ≠ repentantOnly d r ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d r : Bool) :
    ((words.drop 37).take 6 = ["אלימא", "שבין", "שוגג", "לא", "שבין", "מזיד"] ∧
     (words.drop 43).take 7 = ["הא", "קתני", "לא", "אם", "אמרת", "בחטאת", "ואשם"]) ∧
    (repentantOnly d r ≠ inadvertentOnly d r ↔ d = r) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.DeliberatenessAndRepentanceAsSeparateAxes
