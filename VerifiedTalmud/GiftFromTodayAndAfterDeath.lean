import VerifiedTalmud.Catalog
/-! 19a:14–15. The flags mark that it says “from today” and “after death”. With both it is a gift that takes effect. The flags mark the two parts of the formula. If either is missing he does not acquire. -/
namespace Talmud.GiftFromTodayAndAfterDeath
open Catalog

def paragraph14 : List String := ["דייתיקי", "מתנה", "וכו':", "ת\"ר", "איזו", "היא", "דייתיקי", "דא", "תהא", "למיקם", "ולהיות", "שאם", "מת", "נכסיו", "לפלוני", "מתנה", "כל", "שכתוב", "בו", "מהיום", "ולאחר", "מיתה"]
def paragraph15 : List String := ["אלמא", "אי", "כתיבא", "מהיום", "ולאחר", "מיתה", "הוא", "דקני", "ואי", "לא", "לא", "קני"]

def words : List String := paragraph14 ++ paragraph15
abbrev deathbedGift (fromToday afterDeath : Bool) : Bool := fromToday && afterDeath
abbrev acquires (writtenToday writtenAfterDeath : Bool) : Bool := writtenToday && writtenAfterDeath

theorem textualCase (t d : Bool) :
    ((words.drop 19).take 3 = ["מהיום", "ולאחר", "מיתה"]) ∧
    (deathbedGift t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (t d : Bool) :
    ((words.drop 30).take 4 = ["ואי", "לא", "לא", "קני"]) ∧
    (acquires t d = false ↔ t = false ∨ d = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.GiftFromTodayAndAfterDeath
