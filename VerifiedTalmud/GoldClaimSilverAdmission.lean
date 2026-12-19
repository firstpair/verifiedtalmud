import VerifiedTalmud.Catalog
/-! 38b:14. The listed coins count as one kind of currency. Assume the other conditions for a partial admission. A claim for a weight of metal identifies the substance. An equal weight of silver does not admit part of that gold. -/
namespace Talmud.GoldClaimSilverAdmission
open Catalog

def words : List String := ["ליטרא", "זהב", "יש", "לי", "בידך", "אין", "לך", "בידי", "אלא", "ליטרא", "כסף", "פטור", "דינר", "זהב", "יש", "לי", "בידך", "אין", "לך", "בידי", "אלא", "דינר", "כסף", "וטריסית", "ופונדיות", "ופרוטה", "חייב", "שהכל", "מין", "מטבע", "אחת"]

inductive ClaimUnit where
  | coin
  | weight
def requiresOath : ClaimUnit → Bool
  | .coin => true
  | .weight => false

theorem textualCase  :
    ((words.drop 12).take 5 = ["דינר", "זהב", "יש", "לי", "בידך"] ∧
     (words.drop 26).take 5 = ["חייב", "שהכל", "מין", "מטבע", "אחת"]) ∧
    (requiresOath .coin = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : ClaimUnit) :
    ((words.drop 0).take 12 = ["ליטרא", "זהב", "יש", "לי", "בידך", "אין", "לך", "בידי", "אלא", "ליטרא", "כסף", "פטור"]) ∧
    (requiresOath x = false ↔ x = .weight) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [requiresOath]

end Talmud.GoldClaimSilverAdmission
