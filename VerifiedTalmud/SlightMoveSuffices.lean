import VerifiedTalmud.Catalog
/-! 38b:9. Slightly. Slightly. -/
namespace Talmud.SlightMoveSuffices
open Catalog

def words : List String := ["ותנן", "נמי", "אם", "הבטחתו", "שנושא", "את", "כפיו", "וחוזר", "לתפלתו", "רשאי", "והוינן", "בה", "הא", "לא", "עקר", "אלא", "דנד", "פורתא", "הכא", "נמי", "דעקר", "פורתא"]

abbrev suffices4678 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 6 = ["הא", "לא", "עקר", "אלא", "דנד", "פורתא"]) ∧
    (suffices4678 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["הכא", "נמי", "דעקר", "פורתא"]) ∧
    (suffices4678 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlightMoveSuffices
