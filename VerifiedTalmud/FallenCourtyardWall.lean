import VerifiedTalmud.Catalog
/-! 5a:5. Height in cubits. He is presumed to have paid. -/
namespace Talmud.FallenCourtyardWall
open Catalog

def words : List String := ["מתני׳", "כותל", "חצר", "שנפל", "מחייבין", "אותו", "לבנותו", "עד", "ארבע", "אמות", "בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]

abbrev mustBuild3057 (cubits : Nat) : Bool := cubits ≤ 4

theorem textualCase  :
    ((words.drop 1).take 9 = ["כותל", "חצר", "שנפל", "מחייבין", "אותו", "לבנותו", "עד", "ארבע", "אמות"]) ∧
    (mustBuild3057 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]) ∧
    (mustBuild3057 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FallenCourtyardWall
