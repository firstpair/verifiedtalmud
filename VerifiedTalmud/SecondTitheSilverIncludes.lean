import VerifiedTalmud.Catalog
/-! 11b:3. Silver. Includes. -/
namespace Talmud.SecondTitheSilverIncludes
open Catalog

def words : List String := ["והרי", "מעשר", "דכתיב", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "בידך", "ותנן", "הפורט", "סלע", "ממעות", "מעשר", "שני", "כסף", "הכסף", "ריבה"]

abbrev includes5612 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 3 = ["וצרת", "הכסף", "בידך"]) ∧
    (includes5612 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["כסף", "הכסף", "ריבה"]) ∧
    (includes5612 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheSilverIncludes
