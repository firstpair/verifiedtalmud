import VerifiedTalmud.Catalog
/-! 57b:1. Not. Chuppa. -/
namespace Talmud.NotEatUntilChuppa
open Catalog

def words : List String := ["אין", "האשה", "אוכלת", "בתרומה", "עד", "שתכנס", "לחופה:"]

abbrev eats5423 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["אין", "האשה", "אוכלת", "בתרומה"]) ∧
    (eats5423 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["עד", "שתכנס", "לחופה:"]) ∧
    (eats5423 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotEatUntilChuppa
