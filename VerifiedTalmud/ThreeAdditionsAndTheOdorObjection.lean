import VerifiedTalmud.Catalog
/-! 75a:7. The list records the proposed additions in order before the Gemara tests their exclusivity. The quoted rule includes temporary and permanent cases. Whether the particular odor is in scope remains to be interpreted. -/
namespace Talmud.ThreeAdditionsAndTheOdorObjection
open Catalog

def words : List String := ["כל", "מומין", "שפוסלין", "וכו':", "תנא", "הוסיפו", "עליהן", "זיעה", "ושומא", "וריח", "הפה", "והני", "בכהני", "לא", "פסלי", "והתנן", "הזקן", "והחולה", "והמזוהם", "ותנן", "מומין", "אלו", "בין", "קבועין", "בין", "עוברין", "פסולין", "באדם"]

abbrev additions662 := ["sweat","mole","breath"]
abbrev excluded662 (permanent relevant : Bool) := relevant && (permanent || !permanent)

theorem textualCase  :
    ((words.drop 5).take 6 = ["הוסיפו", "עליהן", "זיעה", "ושומא", "וריח", "הפה"]) ∧
    (additions662.length = 3 ∧ additions662[0]? = some "sweat" ∧ additions662[2]? = some "breath") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 20).take 8 = ["מומין", "אלו", "בין", "קבועין", "בין", "עוברין", "פסולין", "באדם"]) ∧
    (excluded662 true r = excluded662 false r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThreeAdditionsAndTheOdorObjection
