import VerifiedTalmud.Catalog
/-! 101a:14–15. Model the special persistence of Sabbatical status as sufficient to explain disposal at the prescribed time. Compare the predictions for persistence with and without an independent statutory reason. The argument leaves the general question open. -/
namespace Talmud.TheDyedGarmentAsSpecialEvidence
open Catalog

def paragraph14 : List String := ["תלמוד", "לומר", "(ויקרא", "יט,", "כג)", "וערלתם", "ערלתו", "את", "פריו", "ערלים", "לא", "יאכל", "לרבות", "את", "כולם"]
def paragraph15 : List String := ["תא", "שמע", "בגד", "שצבעו", "בקליפי", "שביעית", "ידלק", "שאני", "התם", "דאמר", "קרא", "(ויקרא", "כה,", "ז)", "תהיה", "בהויתה", "תהא"]

def words : List String := paragraph14 ++ paragraph15
abbrev retained (ordinary special : Bool) := ordinary || special

theorem textualCase (o : Bool) :
    ((words.drop 17).take 5 = ["בגד", "שצבעו", "בקליפי", "שביעית", "ידלק"] ∧
     (words.drop 29).take 3 = ["תהיה", "בהויתה", "תהא"]) ∧
    (retained o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    ((words.drop 22).take 4 = ["שאני", "התם", "דאמר", "קרא"] ∧
     (words.drop 29).take 3 = ["תהיה", "בהויתה", "תהא"]) ∧
    (retained true s ≠ retained false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheDyedGarmentAsSpecialEvidence
