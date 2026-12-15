import VerifiedTalmud.Catalog
/-! 91b:13. Use distinct identifiers for the two people in the proposed alternative. The comparison transfers sameness within each pair without identifying the injured person with the deceased. -/
namespace Talmud.IdentityAcrossDeathAndRestoration
open Catalog

def words : List String := ["ת\"ר", "אני", "אמית", "ואחיה", "יכול", "שתהא", "מיתה", "באחד", "וחיים", "באחד", "כדרך", "שהעולם", "נוהג", "ת\"ל", "מחצתי", "ואני", "ארפא", "מה", "מחיצה", "ורפואה", "באחד", "אף", "מיתה", "וחיים", "באחד", "מיכן", "תשובה", "לאומרין", "אין", "תחיית", "המתים", "מן", "התורה"]

abbrev same64 (a b : Nat) := a = b
abbrev analogy64 (injured healed dead restored : Nat) := same64 injured healed → same64 dead restored

theorem textualCase  :
    ((words.drop 4).take 9 = ["יכול", "שתהא", "מיתה", "באחד", "וחיים", "באחד", "כדרך", "שהעולם", "נוהג"]) ∧
    (¬ same64 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i d r : Nat) :
    ((words.drop 17).take 8 = ["מה", "מחיצה", "ורפואה", "באחד", "אף", "מיתה", "וחיים", "באחד"]) ∧
    (analogy64 i i d r → d = r) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h rfl

end Talmud.IdentityAcrossDeathAndRestoration
