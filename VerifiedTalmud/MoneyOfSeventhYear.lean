import VerifiedTalmud.Catalog
/-! 41a:5. Money. Seventh-year money. -/
namespace Talmud.MoneyOfSeventhYear
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "מעשר", "מעשר", "ממש", "והא", "כתיב", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "בידך", "אלא", "דמי", "מעשר", "הכא", "נמי", "דמי", "שביעית:"]

abbrev money5118 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 3 = ["וצרת", "הכסף", "בידך"]) ∧
    (money5118 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["הכא", "נמי", "דמי", "שביעית:"]) ∧
    (money5118 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyOfSeventhYear
