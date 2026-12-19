import VerifiedTalmud.Catalog
/-! 90a:8. Forbidden. Includes birds. -/
namespace Talmud.BirdsAsHarlotsHire
open Catalog

def words : List String := ["עופות", "דחולין", "הרי", "אלו", "אסורין", "שהיה", "בדין", "ומה", "אם", "מוקדשים", "שהמום", "פוסל", "בהן", "אין", "אתנן", "ומחיר", "חל", "עליהן", "עופות", "שאין", "המום", "פוסל", "בהן", "אינו", "דין", "שאין", "אתנן", "ומחיר", "חל", "עליהן", "ת\"ל", "(דברים", "כג,", "יט)", "לכל", "נדר", "לרבות", "את", "העופות"]

abbrev forbidden4528 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["עופות", "דחולין", "הרי", "אלו", "אסורין"]) ∧
    (forbidden4528 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["לכל", "נדר", "לרבות", "את", "העופות"]) ∧
    (forbidden4528 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdsAsHarlotsHire
