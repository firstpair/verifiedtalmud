import VerifiedTalmud.Catalog
/-! 43a:8–9. The flag records that the woman is fit for the whole of him. The flag records that the man held back part of the acquisition. The half slave did not. -/
namespace Talmud.HalfSlaveBetroths
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "שקידש", "בת", "חורין", "מהו", "אם", "תמצא", "לומר", "בן", "ישראל", "שאמר", "לבת", "ישראל", "התקדשי", "לחציי", "מקודשת", "דחזיא", "לכוליה", "הא", "לא", "חזיא", "לכוליה"]
def paragraph9 : List String := ["ואם", "תמצא", "לומר", "בן", "ישראל", "המקדש", "חצי", "אשה", "אינה", "מקודשת", "דשייר", "בקנינו", "והא", "עבד", "לא", "שייר", "בקנינו", "מאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitForWhole (wholeFree : Bool) := wholeFree
abbrev leftOver (heldBack : Bool) := heldBack

theorem textualCase (w : Bool) :
    ((words.drop 20).take 9 = ["התקדשי", "לחציי", "מקודשת", "דחזיא", "לכוליה", "הא", "לא", "חזיא", "לכוליה"]) ∧
    (fitForWhole w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (u : Bool) :
    ((words.drop 39).take 7 = ["דשייר", "בקנינו", "והא", "עבד", "לא", "שייר", "בקנינו"]) ∧
    (leftOver true ≠ leftOver false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HalfSlaveBetroths
