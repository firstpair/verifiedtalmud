import VerifiedTalmud.Catalog
/-! 92b:1. Test the precise defense in this clause, holding the retained parcel’s grade fixed. Restrict the test to the stated defense. Leave other collection rights undecided. -/
namespace Talmud.LeavingEquivalentLandForTheCreditor
open Catalog

def words : List String := ["אבל", "שבק", "בינונית", "דכוותה", "מצי", "א\"ל", "הנחתי", "לך", "מקום", "לגבות", "הימנו"]

abbrev defense (left intermediate comparable : Bool) := left && intermediate && comparable

theorem textualCase (c : Bool) :
    ((words.drop 0).take 4 = ["אבל", "שבק", "בינונית", "דכוותה"]) ∧
    (defense true true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i c l : Bool) :
    ((words.drop 6).take 5 = ["הנחתי", "לך", "מקום", "לגבות", "הימנו"]) ∧
    (defense false i c = false ∧ (defense l true true = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> cases l <;> decide

end Talmud.LeavingEquivalentLandForTheCreditor
