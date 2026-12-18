import VerifiedTalmud.Catalog
/-! 22a:1. Two against two; the flag says whether it concerns lineage. It is merely revealing, so it is settled. -/
namespace Talmud.TwoAgainstTwo
open Catalog

def words : List String := ["תרי", "ותרי", "נינהו", "אי", "ערער", "דפגם", "משפחה", "גלוי", "מלתא", "בעלמא", "הוא", "לעולם", "אימא", "לך", "ערער", "דגזלנותא", "וקאמרי", "הני", "ידעינן", "ביה", "דעבד", "תשובה"]

abbrev settled2751 (lineage : Bool) : Bool := lineage

theorem textualCase  :
    ((words.drop 0).take 3 = ["תרי", "ותרי", "נינהו"]) ∧
    (settled2751 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 8 = ["אי", "ערער", "דפגם", "משפחה", "גלוי", "מלתא", "בעלמא", "הוא"]) ∧
    (settled2751 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAgainstTwo
