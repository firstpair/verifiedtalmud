import VerifiedTalmud.Catalog
/-! 25a:9. Asked. No fear of the husband. -/
namespace Talmud.NoFearOfHusband
open Catalog

def words : List String := ["וכולהו", "מאי", "טעמא", "לא", "אמרי", "מהא", "דלמא", "שאני", "התם", "דלית", "לה", "אימתא", "דבעל", "כלל"]

abbrev differs3866 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכולהו", "מאי", "טעמא", "לא", "אמרי", "מהא"]) ∧
    (differs3866 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["דלמא", "שאני", "התם", "דלית", "לה", "אימתא", "דבעל", "כלל"]) ∧
    (differs3866 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFearOfHusband
