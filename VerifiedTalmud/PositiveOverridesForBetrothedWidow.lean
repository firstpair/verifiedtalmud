import VerifiedTalmud.Catalog
/-! 61a:10. The flag says whether she was widowed from marriage. The positive command should override. -/
namespace Talmud.PositiveOverridesForBetrothedWidow
open Catalog

def words : List String := ["גמ׳", "קא", "פסיק", "ותני", "לא", "שנא", "מן", "האירוסין", "ולא", "שנא", "מן", "הנשואין", "בשלמא", "מן", "הנשואין", "עשה", "ולא", "תעשה", "הוא", "ואין", "עשה", "דוחה", "ל\"ת", "ועשה", "אלא", "מן", "האירוסין", "יבא", "עשה", "וידחה", "את", "לא", "תעשה"]

abbrev overrides3044 (fromMarriage : Bool) : Bool := !fromMarriage

theorem textualCase  :
    ((words.drop 12).take 7 = ["בשלמא", "מן", "הנשואין", "עשה", "ולא", "תעשה", "הוא"]) ∧
    (overrides3044 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 9 = ["אלא", "מן", "האירוסין", "יבא", "עשה", "וידחה", "את", "לא", "תעשה"]) ∧
    (overrides3044 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PositiveOverridesForBetrothedWidow
