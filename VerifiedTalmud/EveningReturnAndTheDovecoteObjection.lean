import VerifiedTalmud.Catalog
/-! 24a:15. Explicit return records the opening wording only. The status of pitcher nesters at evening is left open. Use the dovecote case as a witness against the proposed universal exclusion. -/
namespace Talmud.EveningReturnAndTheDovecoteObjection
open Catalog

def words : List String := ["והרי", "יוני", "שובך", "ויוני", "עלייה", "דבאין", "לכלובן", "לערב", "ותניא", "הצד", "יוני", "שובך", "ויוני", "עלייה", "וצפרים", "שקננו", "בטפיחין", "בבירות", "חייב"]

inductive Bird where | dovecote | loft | pitcher deriving DecidableEq
abbrev explicitReturn (b : Bird) := b ≠ .pitcher
abbrev listed (b : Bird) := b ∈ [Bird.dovecote,.loft,.pitcher]

theorem textualCase (b : Bird) :
    ((words.drop 1).take 7 = ["יוני", "שובך", "ויוני", "עלייה", "דבאין", "לכלובן", "לערב"] ∧
     (words.drop 9).take 10 = ["הצד", "יוני", "שובך", "ויוני", "עלייה", "וצפרים", "שקננו", "בטפיחין", "בבירות", "חייב"]) ∧
    (explicitReturn b ∧ listed b ↔ b = .dovecote ∨ b = .loft) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 5).take 3 = ["דבאין", "לכלובן", "לערב"] ∧
     (words.drop 8).take 6 = ["ותניא", "הצד", "יוני", "שובך", "ויוני", "עלייה"] ∧
     (words.drop 18).take 1 = ["חייב"]) ∧
    (¬ (∀ b, explicitReturn b → ¬ listed b)) := by
  refine ⟨by decide, ?_⟩
  intro h; exact h .dovecote (by decide) (by decide)

end Talmud.EveningReturnAndTheDovecoteObjection
