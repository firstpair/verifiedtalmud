import VerifiedTalmud.Catalog
/-! 15a:1. The flag says whether she was already damaged. Fifty each. -/
namespace Talmud.FiftyForBothHusbands
open Catalog

def words : List String := ["אילו", "באו", "עליה", "שנים", "אחד", "שלא", "כדרכה", "ואחד", "כדרכה", "יאמרו", "בעל", "פגומה", "חמשים", "בעל", "שלמה", "חמשים"]

abbrev fine3486 (damaged : Bool) : Nat := 50

theorem textualCase  :
    ((words.drop 0).take 9 = ["אילו", "באו", "עליה", "שנים", "אחד", "שלא", "כדרכה", "ואחד", "כדרכה"]) ∧
    (fine3486 true = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["יאמרו", "בעל", "פגומה", "חמשים", "בעל", "שלמה", "חמשים"]) ∧
    (fine3486 false = 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiftyForBothHusbands
