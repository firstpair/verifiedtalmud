import VerifiedTalmud.Catalog
/-! 12b:8. The flag says whether minor. Also. -/
namespace Talmud.AllOtherTransgressions
open Catalog

def words : List String := ["\"על", "שאר", "עבירות", "שבתורה", "הקלות", "והחמורות", "הזדונות", "והשגגות", "כו'\""]

abbrev atoned3455 (minor : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["\"על", "שאר", "עבירות", "שבתורה", "הקלות", "והחמורות"]) ∧
    (atoned3455 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["הזדונות", "והשגגות", "כו'\""]) ∧
    (atoned3455 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllOtherTransgressions
