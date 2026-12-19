import VerifiedTalmud.Catalog
/-! 83a:22. Permitted. Outside. -/
namespace Talmud.PermittedForHarlotry
open Catalog

def words : List String := ["ובמאי", "אילימא", "בעל", "מנת", "הרי", "הותרה", "אצלו", "בזנות", "אלא", "בחוץ"]

abbrev outside5155 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["אילימא", "בעל", "מנת", "הרי", "הותרה", "אצלו", "בזנות"]) ∧
    (outside5155 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 2 = ["אלא", "בחוץ"]) ∧
    (outside5155 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedForHarlotry
