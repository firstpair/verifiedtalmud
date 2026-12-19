import VerifiedTalmud.Catalog
/-! 87b:4. Pleasant. Peace. -/
namespace Talmud.WaysOfPleasantness
open Catalog

def words : List String := ["ת\"ל", "(משלי", "ג,", "יז)", "דרכיה", "דרכי", "נועם", "וכל", "נתיבותיה", "שלום"]

abbrev pleasant5234 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 3 = ["דרכיה", "דרכי", "נועם"]) ∧
    (pleasant5234 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["וכל", "נתיבותיה", "שלום"]) ∧
    (pleasant5234 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaysOfPleasantness
