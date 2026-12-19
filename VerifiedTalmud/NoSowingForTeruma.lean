import VerifiedTalmud.Catalog
/-! 34b:7. No sowing. No sowing. -/
namespace Talmud.NoSowingForTeruma
open Catalog

def words : List String := ["מכדי", "זריעה", "נינהו", "מה", "לי", "השיקן", "ואח\"כ", "הקדישן", "מה", "לי", "הקדישן", "ואחר", "כך", "השיקן", "אלמא", "אין", "זריעה", "להקדש", "הכא", "נמי", "אין", "זריעה", "לתרומה"]

abbrev sowing4962 : Bool := false

theorem textualCase  :
    ((words.drop 14).take 4 = ["אלמא", "אין", "זריעה", "להקדש"]) ∧
    (sowing4962 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["הכא", "נמי", "אין", "זריעה", "לתרומה"]) ∧
    (sowing4962 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoSowingForTeruma
