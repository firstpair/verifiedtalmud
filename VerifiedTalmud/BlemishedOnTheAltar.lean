import VerifiedTalmud.Catalog
/-! 6b:13–14. The flags mark burning the whole animal and burning part of it. The word of them extends the verse to part. Act 0 is burning on the altar, act 1 sprinkling its blood, act 2 using it as the scapegoat. The flag marks a blemish. -/
namespace Talmud.BlemishedOnTheAltar
open Catalog

def paragraph13 : List String := ["ואשה", "לא", "תתנו", "מהם", "אלו", "אשים", "אין", "לי", "אלא", "כולן", "מקצתן", "מנין", "ת\"ל", "מהם"]
def paragraph14 : List String := ["זריקת", "דמים", "מנין", "ת\"ל", "על", "המזבח", "לה'", "לרבות", "שעיר", "המשתלח"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbiddenOffering (whole part : Bool) : Bool := whole || part
abbrev prohibitedUse (act : Nat) (blemished : Bool) : Bool := blemished && act ≤ 2

theorem textualCase (w p : Bool) :
    ((words.drop 0).take 12 = ["ואשה", "לא", "תתנו", "מהם", "אלו", "אשים", "אין", "לי", "אלא", "כולן", "מקצתן", "מנין"]) ∧
    (forbiddenOffering w true = true ∧ forbiddenOffering true p = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence  :
    ((words.drop 14).take 3 = ["זריקת", "דמים", "מנין"] ∧
     (words.drop 21).take 3 = ["לרבות", "שעיר", "המשתלח"]) ∧
    (prohibitedUse 1 true = true ∧ prohibitedUse 2 true = true ∧ prohibitedUse 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedOnTheAltar
