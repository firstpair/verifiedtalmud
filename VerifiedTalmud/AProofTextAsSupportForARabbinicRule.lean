import VerifiedTalmud.Catalog
/-! 25a:20. The objection assumes this implication. A supporting citation gives a counterexample. Restrict the alternatives to direct derivation and an asmakhta for a rabbinic rule. -/
namespace Talmud.AProofTextAsSupportForARabbinicRule
open Catalog

def words : List String := ["ומי", "מספקא", "ליה", "והא", "קרא", "קאמר", "מדרבנן", "וקרא", "אסמכתא", "בעלמא", "הוא"]

inductive Basis61 where | direct | support deriving DecidableEq
open Basis61
abbrev citation61 (b : Basis61) := b = direct ∨ b = support
abbrev forces61 (b : Basis61) := b = direct

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומי", "מספקא", "ליה", "והא", "קרא", "קאמר"]) ∧
    (citation61 support ∧ ¬ forces61 support) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Basis61) :
    ((words.drop 6).take 5 = ["מדרבנן", "וקרא", "אסמכתא", "בעלמא", "הוא"]) ∧
    ((citation61 b ∧ ¬ forces61 b) ↔ b = support) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AProofTextAsSupportForARabbinicRule
