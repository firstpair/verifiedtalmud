import VerifiedTalmud.Catalog
/-! 11a:13. Use numerical person identifiers. Compare acquisition by the redeemer with retention by the original owner as alternatives in the question. This computes the premise of the proposed distinction without deciding the analogy. -/
namespace Talmud.TheRedeemerAndTheRetainedSurplus
open Catalog

def words : List String := ["להקדש", "מדמי", "ליה", "ורחמנא", "אמר", "ונתן", "הכסף", "(ויקרא", "כז", "יט)", "וקם", "לו", "או", "דלמא", "כיון", "דקני", "להו", "בביני", "וביני", "לא", "דמי", "להקדש"]

abbrev retained55 (donkey lamb : Nat) := donkey - lamb
abbrev recipient55 (analogy : Bool) (payer owner : Nat) := if analogy then payer else owner

theorem textualCase (p o : Nat) :
    ((words.drop 0).take 3 = ["להקדש", "מדמי", "ליה"] ∧
     (words.drop 5).take 7 = ["ונתן", "הכסף", "(ויקרא", "כז", "יט)", "וקם", "לו"]) ∧
    (recipient55 true p o = recipient55 false p o ↔ p = o) := by
  refine ⟨by decide, ?_⟩
  simp [recipient55]

theorem consequence (d l : Nat) :
    ((words.drop 14).take 8 = ["כיון", "דקני", "להו", "בביני", "וביני", "לא", "דמי", "להקדש"]) ∧
    (0 < retained55 d l ↔ l < d) := by
  refine ⟨by decide, ?_⟩
  unfold retained55
  omega

end Talmud.TheRedeemerAndTheRetainedSurplus
