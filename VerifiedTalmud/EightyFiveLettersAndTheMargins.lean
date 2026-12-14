import VerifiedTalmud.Catalog
/-! 116a:4–5. The number counts letters that can be gathered; eighty-five, as in the passage “When the ark set out”, suffice. The first flag marks the place where the writing was, the second a blank margin. The place of the writing was sanctified with the writing; only the margins are in question. -/
namespace Talmud.EightyFiveLettersAndTheMargins
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "הגליונין", "של", "ס\"ת", "מצילין", "אותן", "מפני", "הדליקה", "או", "אין", "מצילין", "אותן", "מפני", "הדליקה", "ת\"ש", "ס\"ת", "שבלה", "אם", "יש", "בו", "ללקט", "שמונים", "וחמש", "אותיות", "כגון", "פרשת", "ויהי", "בנסוע", "הארון", "מצילין", "ואם", "לאו", "אין", "מצילין", "ואמאי", "תיפוק", "ליה", "משום", "גיליון", "דידיה", "בלה", "שאני"]
def paragraph5 : List String := ["ת\"ש", "ס\"ת", "שנמחק", "אם", "יש", "בו", "ללקט", "שמונים", "וחמש", "אותיות", "כגון", "פרשת", "ויהי", "בנסוע", "הארון", "מצילין", "ואם", "לאו", "אין", "מצילין", "ואמאי", "תיפוק", "ליה", "משום", "גיליון", "דידיה", "מקום", "הכתב", "לא", "קמיבעיא", "לי", "דכי", "קדוש", "אגב", "כתב", "הוא", "דקדוש", "אזל", "כתב", "אזלא", "לה", "קדושתיה", "כי", "קמיבעיא", "לי", "של", "מעלה", "ושל", "מטה", "שבין", "פרשה", "לפרשה", "שבין", "דף", "לדף", "שבתחלת", "הספר", "שבסוף", "הספר", "ותיפוק", "ליה", "משום", "ההוא", "דגייז", "ושדי"]

def words : List String := paragraph4 ++ paragraph5
abbrev rescued (letters : Nat) (scroll : Bool) : Bool := scroll && decide (letters ≥ 85)
abbrev asked (placeOfWriting margin : Bool) : Bool := margin && !placeOfWriting

theorem textualCase  :
    ((words.drop 18).take 7 = ["אם", "יש", "בו", "ללקט", "שמונים", "וחמש", "אותיות"]) ∧
    (rescued 85 true = true ∧ rescued 84 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 5 = ["מקום", "הכתב", "לא", "קמיבעיא", "לי"]) ∧
    (asked false true = true ∧ asked true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightyFiveLettersAndTheMargins
