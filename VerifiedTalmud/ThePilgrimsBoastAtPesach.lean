import VerifiedTalmud.Catalog
/-! 3b:10. Consider only the two Exodus prohibitions quoted by the traveler. Each independently bars eating. His reported eating as a foreigner suffices for a breach regardless of the second condition. -/
namespace Talmud.ThePilgrimsBoastAtPesach
open Catalog

def words : List String := ["ההוא", "ארמאה", "דהוה", "סליק", "ואכיל", "פסחים", "בירושלים", "אמר", "כתיב", "(שמות", "יב,", "מג)", "כל", "בן", "נכר", "לא", "יאכל", "בו", "(שמות", "יב,", "מח)", "כל", "ערל", "לא", "יאכל", "בו", "ואנא", "הא", "קאכילנא", "משופרי", "שופרי"]

abbrev barred194 (foreign uncircumcised : Bool) := foreign || uncircumcised
abbrev breach194 (foreign uncircumcised ate : Bool) := barred194 foreign uncircumcised && ate

theorem textualCase (f u : Bool) :
    ((words.drop 12).take 6 = ["כל", "בן", "נכר", "לא", "יאכל", "בו"] ∧
     (words.drop 21).take 5 = ["כל", "ערל", "לא", "יאכל", "בו"]) ∧
    (barred194 f u = false ↔ f = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases u <;> decide

theorem consequence (u : Bool) :
    ((words.drop 26).take 5 = ["ואנא", "הא", "קאכילנא", "משופרי", "שופרי"]) ∧
    (breach194 true u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ThePilgrimsBoastAtPesach
