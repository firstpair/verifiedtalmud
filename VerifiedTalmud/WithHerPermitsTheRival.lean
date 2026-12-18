import VerifiedTalmud.Catalog
/-! 8b:1. The flag says whether the levirate mitzva applies. Where “with her” applies. -/
namespace Talmud.WithHerPermitsTheRival
open Catalog

def words : List String := ["למישרי", "צרה", "שלא", "במקום", "מצוה", "מאי", "טעמא", "אמר", "קרא", "עליה", "במקום", "עליה", "הוא", "דאסירא", "שלא", "במקום", "עליה", "שריא"]

abbrev permitted3232 (mitzvaApplies : Bool) : Bool := !mitzvaApplies

theorem textualCase  :
    ((words.drop 0).take 5 = ["למישרי", "צרה", "שלא", "במקום", "מצוה"]) ∧
    (permitted3232 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["במקום", "עליה", "הוא", "דאסירא"]) ∧
    (permitted3232 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithHerPermitsTheRival
