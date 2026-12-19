import VerifiedTalmud.Catalog
/-! 64b:12. Priests stood. It is nicer. -/
namespace Talmud.PriestsInRows
open Catalog

def words : List String := ["כהנים", "עומדין", "שורות", "וכו':", "מאי", "טעמא", "אילימא", "דילמא", "שקלי", "דדהבא", "ומעיילי", "דכספא", "הכא", "נמי", "דילמא", "שקלי", "בר", "מאתן", "ומעיילי", "בר", "מאה", "אלא", "דהכי", "שפיר", "טפי:"]

abbrev nicer3791 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["כהנים", "עומדין", "שורות"]) ∧
    (nicer3791 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["אלא", "דהכי", "שפיר", "טפי:"]) ∧
    (nicer3791 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsInRows
