import VerifiedTalmud.Catalog
/-! 79a:4. Classify only the three combinations actually listed. Omission of the dual-use case gives no ruling on its status. Neither use is required for inclusion in the cited list. The final words extend the discussion to contents. -/
namespace Talmud.ThreeClassesOfConsecratedPropertyAndContents
open Catalog

def words : List String := ["מכר", "אשפה", "מכר", "זבלה", "וכו':", "תנן", "התם", "כל", "הראוי", "למזבח", "ולא", "לבדק", "הבית", "לבדק", "הבית", "ולא", "למזבח", "לא", "למזבח", "ולא", "לבדק", "הבית", "מועלין", "בהן", "ובמה", "שבתוכן"]

abbrev listed74 (altar upkeep : Bool) := (altar && !upkeep) || (upkeep && !altar) || (!altar && !upkeep)

theorem textualCase (a u : Bool) :
    ((words.drop 7).take 15 = ["כל", "הראוי", "למזבח", "ולא", "לבדק", "הבית", "לבדק", "הבית", "ולא", "למזבח", "לא", "למזבח", "ולא", "לבדק", "הבית"]) ∧
    (listed74 a u = false ↔ a = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

theorem consequence  :
    ((words.drop 17).take 9 = ["לא", "למזבח", "ולא", "לבדק", "הבית", "מועלין", "בהן", "ובמה", "שבתוכן"]) ∧
    (listed74 false false = true ∧ words.reverse.take 3 = ["שבתוכן","ובמה","בהן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeClassesOfConsecratedPropertyAndContents
