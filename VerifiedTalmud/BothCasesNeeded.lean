import VerifiedTalmud.Catalog
/-! 25b:3. There the time had not come. No karet. -/
namespace Talmud.BothCasesNeeded
open Catalog

def words : List String := ["צריכא", "דאי", "אשמעינן", "התם", "משום", "דלא", "מטא", "זמן", "חיובא", "דפסח", "אבל", "הכא", "דמטא", "זמן", "ק\"ש", "אימא", "לא", "צריכא", "ואי", "אשמעי'", "הכא", "משום", "דליכא", "כרת", "אבל", "התם", "דאיכא", "כרת", "אימא", "לא", "צריכא"]

abbrev needed3709 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 10 = ["צריכא", "דאי", "אשמעינן", "התם", "משום", "דלא", "מטא", "זמן", "חיובא", "דפסח"]) ∧
    (needed3709 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["ואי", "אשמעי'", "הכא", "משום", "דליכא", "כרת"]) ∧
    (needed3709 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothCasesNeeded
