import VerifiedTalmud.Catalog
/-! 43a:1–2. The flag says whether the danger is common. New beams commonly break. -/
namespace Talmud.CommonFireHazards
open Catalog

def paragraph1 : List String := ["איתיביה", "כופין", "קערה", "על", "הנר", "שלא", "יאחז", "בקורה", "בבתי", "גחיני", "דשכיח", "בהו", "דליקה"]
def paragraph2 : List String := ["וכן", "קורה", "שנשברה", "סומכין", "אותה", "בספסל", "ובארוכות", "המטה", "בכשורי", "חדתי", "דעבידי", "דפקעי"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted3213 (common : Bool) : Bool := common

theorem textualCase  :
    ((words.drop 1).take 12 = ["כופין", "קערה", "על", "הנר", "שלא", "יאחז", "בקורה", "בבתי", "גחיני", "דשכיח", "בהו", "דליקה"]) ∧
    (permitted3213 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["בכשורי", "חדתי", "דעבידי", "דפקעי"]) ∧
    (permitted3213 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommonFireHazards
