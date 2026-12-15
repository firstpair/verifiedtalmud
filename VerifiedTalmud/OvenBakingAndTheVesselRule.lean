import VerifiedTalmud.Catalog
/-! 74b:12–13. Represent Rav Pappa’s exclusion explicitly. The vessel flag allows testing a broader reading based on vessel use alone. The deep pan requires an initial placement in the vessel. Compare an oven offering regardless of incidental utensils. -/
namespace Talmud.OvenBakingAndTheVesselRule
open Catalog

def paragraph12 : List String := ["גמ׳", "למעוטי", "מאי", "אמר", "רב", "פפא", "למעוטי", "מנחת", "מאפה"]
def paragraph13 : List String := ["תנו", "רבנן", "(ויקרא", "ב,", "ז)", "ואם", "מנחת", "מרחשת", "קרבנך", "סלת", "בשמן", "תעשה", "מלמד", "שטעונה", "מתן", "שמן", "בכלי", "קרבנך", "קרבנך", "לגזירה", "שווה"]

def words : List String := paragraph12 ++ paragraph13
abbrev coveredByRule (vessel oven : Bool) := vessel && !oven

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 6 = ["אמר", "רב", "פפא", "למעוטי", "מנחת", "מאפה"]) ∧
    (coveredByRule v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 12 = ["ואם", "מנחת", "מרחשת", "קרבנך", "סלת", "בשמן", "תעשה", "מלמד", "שטעונה", "מתן", "שמן", "בכלי"]) ∧
    (coveredByRule true false ≠ coveredByRule v true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OvenBakingAndTheVesselRule
