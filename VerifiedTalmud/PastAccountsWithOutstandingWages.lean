import VerifiedTalmud.Catalog
/-! 150b:1–3. Fix a past project and vary whether workers still have wages outstanding. Exclude other uses for the calculation. Compare calculations involving a future budget with statements confined to past expense. -/
namespace Talmud.PastAccountsWithOutstandingWages
open Catalog

def paragraph1 : List String := ["ושל", "מה", "בכך", "מותר", "לחושבן"]
def paragraph2 : List String := ["ורמינהו", "חושבין", "חשבונות", "שאינן", "צריכין", "ואין", "מחשבין", "חשבונות", "שצריכין", "בשבת", "כיצד", "אומר", "אדם", "לחבירו", "כך", "וכך", "פועלים", "הוצאתי", "על", "שדה", "זו", "כך", "וכך", "דינרין", "הוצאתי", "על", "דירה", "זו", "אבל", "לא", "יאמר", "לו", "כך", "וכך", "הוצאתי", "וכך", "וכך", "אני", "עתיד", "להוציא"]
def paragraph3 : List String := ["ולטעמיך", "קשיא", "לך", "היא", "גופא", "אלא", "הא", "דאיכא", "אגרא", "דאגירא", "גביה", "הא", "דליכא", "אגרא", "דאגירא", "גביה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayCalculate (future wagesDue : Bool) := !(future || wagesDue)

theorem textualCase (d : Bool) :
    ((words.drop 6).take 4 = ["חושבין", "חשבונות", "שאינן", "צריכין"] ∧
     (words.drop 51).take 10 = ["הא", "דאיכא", "אגרא", "דאגירא", "גביה", "הא", "דליכא", "אגרא", "דאגירא", "גביה:"]) ∧
    (mayCalculate false d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 37).take 8 = ["כך", "וכך", "הוצאתי", "וכך", "וכך", "אני", "עתיד", "להוציא"] ∧
     (words.drop 56).take 5 = ["הא", "דליכא", "אגרא", "דאגירא", "גביה:"]) ∧
    (mayCalculate false d ≠ mayCalculate true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PastAccountsWithOutstandingWages
