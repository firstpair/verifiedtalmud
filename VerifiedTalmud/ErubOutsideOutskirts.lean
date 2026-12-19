import VerifiedTalmud.Catalog
/-! 60b:6. Asked. Outside outskirts. -/
namespace Talmud.ErubOutsideOutskirts
open Catalog

def words : List String := ["הנותן", "עירובו", "בתוך", "עיבורה", "וכו':", "חוץ", "לתחום", "ס\"ד", "אלא", "אימא", "חוץ", "לעיבורה:"]

abbrev outskirts4933 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 3 = ["חוץ", "לתחום", "ס\"ד"]) ∧
    (outskirts4933 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["אלא", "אימא", "חוץ", "לעיבורה:"]) ∧
    (outskirts4933 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErubOutsideOutskirts
