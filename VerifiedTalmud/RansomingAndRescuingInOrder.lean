import VerifiedTalmud.Catalog
/-! 13a:8–9. The first flag says the matter is saving life or returning a lost item, the second that both are at risk of degradation in captivity. A man precedes for life and lost property; a woman precedes for clothing and ransom unless both face degradation. People are numbered 0 father, 1 teacher, 2 himself, 3 mother, and the definition gives each one’s place in the ransom order. He precedes his teacher, his teacher his father, and his mother precedes them all. -/
namespace Talmud.RansomingAndRescuingInOrder
open Catalog

def paragraph8 : List String := ["מתני׳", "האיש", "קודם", "לאשה", "להחיות", "ולהשב", "אבדה", "והאשה", "קודמת", "לאיש", "לכסות", "ולהוציא", "מבית", "השבי", "בזמן", "ששניהם", "עומדים", "בקלקלה", "האיש", "קודם", "לאשה:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "היה", "הוא", "ואביו", "ורבו", "בשבי", "הוא", "קודם", "לרבו", "ורבו", "קודם", "לאביו", "אמו", "קודמת", "לכולם"]

def words : List String := paragraph8 ++ paragraph9
abbrev manFirst (lifeOrLostItem bothAtRisk : Bool) : Bool := lifeOrLostItem || bothAtRisk
abbrev ransomRank (who : Nat) : Nat := if who = 3 then 0 else if who = 2 then 1 else if who = 1 then 2 else 3

theorem textualCase (r : Bool) :
    ((words.drop 1).take 6 = ["האיש", "קודם", "לאשה", "להחיות", "ולהשב", "אבדה"]) ∧
    (manFirst true r = true ∧ manFirst false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 28).take 9 = ["הוא", "קודם", "לרבו", "ורבו", "קודם", "לאביו", "אמו", "קודמת", "לכולם"]) ∧
    (ransomRank 3 < ransomRank 2 ∧ ransomRank 2 < ransomRank 1 ∧ ransomRank 1 < ransomRank 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RansomingAndRescuingInOrder
