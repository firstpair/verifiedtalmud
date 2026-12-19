import VerifiedTalmud.Catalog
/-! 51a:1. The flag says whether the husband is a priest. Still a priest’s daughter. -/
namespace Talmud.PriestsDaughterMarriedToAnyone
open Catalog

def words : List String := ["אין", "לי", "אלא", "שניסת", "לכהן", "ניסת", "ללוי", "ולישראל", "לעובד", "כוכבים", "לחלל", "לממזר", "ולנתין", "מניין", "ת\"ל", "(ויקרא", "כא,", "ט)", "ובת", "איש", "כהן", "אע\"פ", "שאינה", "כהנת"]

abbrev burned3527 (husbandPriest : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אין", "לי", "אלא", "שניסת", "לכהן"]) ∧
    (burned3527 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["ובת", "איש", "כהן", "אע\"פ", "שאינה", "כהנת"]) ∧
    (burned3527 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsDaughterMarriedToAnyone
