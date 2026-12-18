import VerifiedTalmud.Catalog
/-! 44b:5–6. Only a garlic peel; the flag says whether it was perforated. He is sterile. -/
namespace Talmud.TwoOrificesAGarlicPeelApart
open Catalog

def paragraph5 : List String := ["ותיפוק", "לי", "משום", "עלקא", "בשותת"]
def paragraph6 : List String := ["ת\"ר", "שני", "נקבים", "יש", "בו", "באדם", "אחד", "מוציא", "שתן", "ואחד", "מוציא", "שכבת", "זרע", "ואין", "בין", "זה", "לזה", "אלא", "כקליפת", "השום", "בשעה", "שאדם", "נצרך", "אם", "נקבו", "זה", "לתוך", "זה", "נמצא", "עקר"]

def words : List String := paragraph5 ++ paragraph6
abbrev fertile2454 (perforated : Bool) : Bool := !perforated

theorem textualCase  :
    ((words.drop 18).take 7 = ["ואין", "בין", "זה", "לזה", "אלא", "כקליפת", "השום"]) ∧
    (fertile2454 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["אם", "נקבו", "זה", "לתוך", "זה", "נמצא", "עקר"]) ∧
    (fertile2454 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOrificesAGarlicPeelApart
