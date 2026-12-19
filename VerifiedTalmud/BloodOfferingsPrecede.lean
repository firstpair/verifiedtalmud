import VerifiedTalmud.Catalog
/-! 90a:6. Asked. Blood types precede. -/
namespace Talmud.BloodOfferingsPrecede
open Catalog

def words : List String := ["עופות", "קודמין", "כו':", "אדרבה", "מנחות", "קודמות", "שכן", "ישנן", "בצבור", "כביחיד", "אפ\"ה", "מיני", "דמים", "עדיפי:"]

abbrev bloodFirst4644 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["אדרבה", "מנחות", "קודמות"]) ∧
    (bloodFirst4644 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["אפ\"ה", "מיני", "דמים", "עדיפי:"]) ∧
    (bloodFirst4644 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodOfferingsPrecede
