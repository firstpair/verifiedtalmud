import VerifiedTalmud.Catalog
/-! 28b:1. Certain male or female. Not tumtum or androgynos. -/
namespace Talmud.NotTumtumOrAndrogynos
open Catalog

def words : List String := ["תשלחו", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס", "."]

abbrev included4125 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["תשלחו", "זכר", "ודאי", "נקבה", "ודאית"]) ∧
    (included4125 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ולא", "טומטום", "ואנדרוגינוס", "."]) ∧
    (included4125 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotTumtumOrAndrogynos
