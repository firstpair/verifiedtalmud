import VerifiedTalmud.Catalog
/-! 41a:6–8. Test the Rabbis’ reading of the head clause in this purification case alone. Compare a specific override with its absence while varying whether the whole-head act qualifies as rounding. -/
namespace Talmud.WhyTheHeadClauseIsExplicit
open Catalog

def paragraph6 : List String := ["ורבנן", "האי", "ראשו", "מאי", "דרשי", "ביה", "מיבעי", "להו", "למידחי", "לאו", "דהקפה", "דתניא", "(ויקרא", "יט,", "כז)", "לא", "תקיפו", "פאת", "ראשכם", "יכול", "אף", "מצורע", "כן", "ת\"ל", "ראשו"]
def paragraph7 : List String := ["למה", "לי", "למכתב", "ראשו", "ותיפוק", "ליה", "מזקנו", "דתניא", "(ויקרא", "יד,", "ט)", "זקנו", "מה", "ת\"ל", "לפי", "שנאמר", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אף", "מצורע", "כן", "ת\"ל", "זקנו"]
def paragraph8 : List String := ["למה", "לי", "למכתב", "ראשו", "ולמה", "לי", "למכתב", "זקנו", "צריכי", "דאי", "כתב", "רחמנא", "זקנו", "ולא", "כתב", "ראשו", "הוה", "אמינא", "הקפת", "כל", "הראש", "לא", "שמה", "הקפה", "להכי", "כתב", "רחמנא", "ראשו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev barred (counts overrideGiven : Bool) := counts && !overrideGiven

theorem textualCase (c : Bool) :
    ((words.drop 6).take 5 = ["מיבעי", "להו", "למידחי", "לאו", "דהקפה"] ∧
     (words.drop 19).take 6 = ["יכול", "אף", "מצורע", "כן", "ת\"ל", "ראשו"]) ∧
    (barred c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 60).take 15 = ["דאי", "כתב", "רחמנא", "זקנו", "ולא", "כתב", "ראשו", "הוה", "אמינא", "הקפת", "כל", "הראש", "לא", "שמה", "הקפה"]) ∧
    ((barred c true = barred c false) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyTheHeadClauseIsExplicit
