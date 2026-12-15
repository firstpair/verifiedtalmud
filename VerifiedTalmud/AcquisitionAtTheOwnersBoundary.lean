import VerifiedTalmud.Catalog
/-! 31b:9. Use Ravina’s reading with no lifting. Removed denotes completed exit from the owner’s domain. Leave Ravina unnumbered. Hold the subsequent death fixed and include removal into the public domain in this reading. -/
namespace Talmud.AcquisitionAtTheOwnersBoundary
open Catalog

def words : List String := ["רבינא", "מתני", "לעולם", "דאפקיה", "לרה\"ר", "וברה\"ר", "נמי", "קנה", "ותרוייהו", "בדיוקא", "דהא", "מתני'", "קמיפלגי", "דתנן", "היה", "מושכו", "ויוצא", "ומת", "ברשות", "בעלים", "פטור", "הגביהו", "או", "שהוציאו", "מרשות", "בעלים", "ומת", "חייב"]

abbrev liable (lifted removed : Bool) := lifted || removed

theorem textualCase (r : Bool) :
    ((words.drop 0).take 5 = ["רבינא", "מתני", "לעולם", "דאפקיה", "לרה\"ר"] ∧
     (words.drop 14).take 7 = ["היה", "מושכו", "ויוצא", "ומת", "ברשות", "בעלים", "פטור"]) ∧
    (liable false r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l r : Bool) :
    ((words.drop 21).take 7 = ["הגביהו", "או", "שהוציאו", "מרשות", "בעלים", "ומת", "חייב"]) ∧
    (liable l r = true ↔ l = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.AcquisitionAtTheOwnersBoundary
