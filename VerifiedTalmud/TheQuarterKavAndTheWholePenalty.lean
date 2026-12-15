import VerifiedTalmud.Catalog
/-! 94a:9. Count quarter-kav units in one se’a and assume integral units for this calculation. Once the tolerance is exceeded the whole amount is charged, including the usual quarter. -/
namespace Talmud.TheQuarterKavAndTheWholePenalty
open Catalog

def words : List String := ["ואמרי", "לה", "קנסא", "רובע", "שכיח", "יותר", "לא", "שכיח", "ואיהו", "הוא", "דעריב", "וכיון", "דעריב", "קנסוהו", "רבנן", "בכוליה"]

def removeUnits (quarters : Nat) := if 1 < quarters then quarters else 0

theorem textualCase (q : Nat) :
    ((words.drop 0).take 8 = ["ואמרי", "לה", "קנסא", "רובע", "שכיח", "יותר", "לא", "שכיח"]) ∧
    (removeUnits q > 0 ↔ q ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold removeUnits; split <;> omega

theorem consequence (q : Nat) :
    ((words.drop 11).take 5 = ["וכיון", "דעריב", "קנסוהו", "רבנן", "בכוליה"]) ∧
    (1 < q → removeUnits q = (q - 1) + 1) := by
  refine ⟨by decide, ?_⟩
  unfold removeUnits; split <;> omega

end Talmud.TheQuarterKavAndTheWholePenalty
