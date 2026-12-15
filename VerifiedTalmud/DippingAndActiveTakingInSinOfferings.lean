import VerifiedTalmud.Catalog
/-! 14a:2–5. Fix the other piggul conditions. Only the inner service makes dipping itself essential here. In the external case suppose the blood was put on his hand by another. A new taking is required regardless of the intent flag. -/
namespace Talmud.DippingAndActiveTakingInSinOfferings
open Catalog

def paragraph2 : List String := ["אלא", "הא", "והא", "רבנן", "ולא", "קשיא", "כאן", "בחטאות", "החיצונות", "כאן", "בחטאות", "הפנימיות"]
def paragraph3 : List String := ["חטאות", "החיצונות", "פשיטא", "לא", "כתיב", "בהו", "וטבל"]
def paragraph4 : List String := ["אצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "ולקח", "ואי", "אתי", "קוף", "רמי", "להו", "אידיה", "בעי", "למישקל", "זימנא", "אחריתי", "כמאן", "דכתיב", "וטבל", "דמי"]
def paragraph5 : List String := ["[קמ\"ל]", "להכי", "לא", "כתיב", "וטבל", "דמשמע", "הכי", "ומשמע", "הכי:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev piggulAtDip (inner lateIntent : Bool) := inner && lateIntent
abbrev retake (activelyTook : Bool) := !activelyTook

theorem textualCase (i : Bool) :
    ((words.drop 6).take 6 = ["כאן", "בחטאות", "החיצונות", "כאן", "בחטאות", "הפנימיות"] ∧
     (words.drop 15).take 4 = ["לא", "כתיב", "בהו", "וטבל"]) ∧
    ((piggulAtDip true i ≠ piggulAtDip false i) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 26).take 10 = ["ואי", "אתי", "קוף", "רמי", "להו", "אידיה", "בעי", "למישקל", "זימנא", "אחריתי"] ∧
     (words.drop 41).take 4 = ["להכי", "לא", "כתיב", "וטבל"]) ∧
    (retake false = true ∧ piggulAtDip false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DippingAndActiveTakingInSinOfferings
