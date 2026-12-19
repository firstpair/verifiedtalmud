import VerifiedTalmud.Catalog
/-! 4a:21. For the bread of transgressors the baraita allows immediate use after Passover because an exchange is presumed. In this argument the festival’s end alone is insufficient without the presumption of exchange. The continuation is 4b:1. -/
namespace Talmud.ExchangedLeavenAfterPassover
open Catalog

def words : List String := ["אמרו", "ליה", "רבנן", "לרבא", "תניא", "דמסייע", "לך", "חמצן", "של", "עוברי", "עבירה", "אחר", "הפסח"]

def context4bp1 : List String := ["מותר", "מיד", "מפני", "שהן", "מחליפין"]
def immediatelyPermitted (afterFestival presumedExchange : Bool) : Bool := afterFestival && presumedExchange

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 13 = ["אמרו", "ליה", "רבנן", "לרבא", "תניא", "דמסייע", "לך", "חמצן", "של", "עוברי", "עבירה", "אחר", "הפסח"]) ∧
    ((context4bp1.drop 0).take 5 = ["מותר", "מיד", "מפני", "שהן", "מחליפין"] ∧ (immediatelyPermitted true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (afterFestival presumedExchange : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 13 = ["אמרו", "ליה", "רבנן", "לרבא", "תניא", "דמסייע", "לך", "חמצן", "של", "עוברי", "עבירה", "אחר", "הפסח"]) ∧
    ((context4bp1.drop 0).take 5 = ["מותר", "מיד", "מפני", "שהן", "מחליפין"] ∧ (immediatelyPermitted afterFestival presumedExchange = true ↔ afterFestival = true ∧ presumedExchange = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases afterFestival <;> cases presumedExchange <;> decide

end Talmud.ExchangedLeavenAfterPassover
