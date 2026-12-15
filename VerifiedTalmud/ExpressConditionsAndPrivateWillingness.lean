import VerifiedTalmud.Catalog
/-! 49b:11–12. Use opposite values within each pair. Only fulfillment of the express condition is tested. Compare the stated rule with a hypothetical waiver by private intent. Keep the comparison symmetric between parties. -/
namespace Talmud.ExpressConditionsAndPrivateWillingness
open Catalog

def paragraph11 : List String := ["מתני׳", "ע\"מ", "שאני", "כהן", "ונמצא", "לוי", "לוי", "ונמצא", "כהן", "נתין", "ונמצא", "ממזר", "ממזר", "ונמצא", "נתין", "בן", "עיר", "ונמצא", "בן", "כרך", "בן", "כרך", "ונמצא", "בן", "עיר", "על", "מנת", "שביתי", "קרוב", "למרחץ", "ונמצא", "רחוק", "רחוק", "ונמצא", "קרוב"]
def paragraph12 : List String := ["על", "מנת", "שיש", "לו", "בת", "או", "שפחה", "מגודלת", "ואין", "לו", "או", "על", "מנת", "שאין", "לו", "ויש", "לו", "על", "מנת", "שאין", "לו", "בנים", "ויש", "לו", "או", "על", "מנת", "שיש", "לו", "ואין", "לו", "ובכולם", "אע\"פ", "שאמרה", "בלבי", "היה", "להתקדש", "לו", "אעפ\"כ", "אינה", "מקודשת", "וכן", "היא", "שהטעתו"]

def words : List String := paragraph11 ++ paragraph12
abbrev matchesCondition (claimed actual : Bool) := claimed == actual
abbrev intentAlternative (claimed actual willing : Bool) := matchesCondition claimed actual || willing

theorem textualCase (a b : Bool) :
    ((words.drop 2).take 7 = ["שאני", "כהן", "ונמצא", "לוי", "לוי", "ונמצא", "כהן"] ∧
     (words.drop 28).take 7 = ["קרוב", "למרחץ", "ונמצא", "רחוק", "רחוק", "ונמצא", "קרוב"]) ∧
    (matchesCondition a b = matchesCondition b a ∧ matchesCondition a (!a) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b w : Bool) :
    ((words.drop 52).take 7 = ["על", "מנת", "שאין", "לו", "בנים", "ויש", "לו"] ∧
     (words.drop 69).take 10 = ["בלבי", "היה", "להתקדש", "לו", "אעפ\"כ", "אינה", "מקודשת", "וכן", "היא", "שהטעתו"]) ∧
    (intentAlternative a b w ≠ matchesCondition a b ↔ a ≠ b ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases w <;> decide

end Talmud.ExpressConditionsAndPrivateWillingness
