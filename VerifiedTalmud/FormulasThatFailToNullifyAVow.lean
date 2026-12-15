import VerifiedTalmud.Catalog
/-! 77b:5. Formula 0 is “any vows you will vow, I do not want you to vow”, formula 1 is “this is not a vow”, formula 2 is a proper nullification. The baraita says the first two say nothing. Formula 3 is “you have done well” or “there are none like you”, which confirms the vow so that it stands; it does not nullify. -/
namespace Talmud.FormulasThatFailToNullifyAVow
open Catalog

def words : List String := ["תניא", "האומר", "לאשתו", "כל", "נדרים", "שתדורי", "אי", "אפשי", "שתדורי", "אין", "זה", "נדר", "לא", "אמר", "כלום", "יפה", "עשית", "ואין", "כמותך", "ואם", "לא", "נדרת", "מדירך", "אני", "דבריו", "קיימין"]

abbrev nullifies (formula : Nat) : Bool := formula == 2

theorem textualCase  :
    ((words.drop 9).take 6 = ["אין", "זה", "נדר", "לא", "אמר", "כלום"]) ∧
    (nullifies 0 = false ∧ nullifies 1 = false ∧ nullifies 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["יפה", "עשית", "ואין", "כמותך"]) ∧
    (nullifies 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FormulasThatFailToNullifyAVow
