import VerifiedTalmud.Catalog
/-! 21a:5. Needed. All the more. -/
namespace Talmud.CaveWaterHandsFeet
open Catalog

def words : List String := ["לא", "מי", "מערה", "איצטריכא", "ליה", "שלא", "תאמר", "כל", "גופו", "טובל", "בהן", "ידיו", "ורגליו", "לא", "כל", "שכן"]

abbrev fortiori5701 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["מי", "מערה", "איצטריכא", "ליה"]) ∧
    (fortiori5701 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ידיו", "ורגליו", "לא", "כל", "שכן"]) ∧
    (fortiori5701 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaveWaterHandsFeet
