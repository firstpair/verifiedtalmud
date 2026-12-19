import VerifiedTalmud.Catalog
/-! 119b:19. No theft. The flag says whether owner objects. -/
namespace Talmud.StonecuttersChips
open Catalog

def words : List String := ["ואם", "היה", "עושה", "אצל", "כו':", "ת\"ר", "מסתתי", "אבנים", "אין", "בהם", "משום", "גזל", "מפסגי", "אילנות", "מפסגי", "גפנים", "מנקפי", "היגי", "מנכשי", "זרעים", "ועודרי", "ירקות", "בזמן", "שבעה\"ב", "מקפיד", "עליהם", "יש", "בהן", "משום", "גזל", "אין", "בעל", "הבית", "מקפיד", "עליהן", "הרי", "אלו", "שלו"]

abbrev theft5344 (objects : Bool) : Bool := objects

theorem textualCase  :
    ((words.drop 6).take 6 = ["מסתתי", "אבנים", "אין", "בהם", "משום", "גזל"]) ∧
    (theft5344 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 8 = ["בזמן", "שבעה\"ב", "מקפיד", "עליהם", "יש", "בהן", "משום", "גזל"]) ∧
    (theft5344 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonecuttersChips
