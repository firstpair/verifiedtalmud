import VerifiedTalmud.Catalog
/-! 38a:1. On 37b Rav Pappa stresses that the ox claim alone is listed here. Rav Pappi invokes the ending. For the two claims assume payment on admission. The generalization then forces liability for the omitted claim if it falls within the scope of the rule. The narrow reading excludes the disputed case from the scope and permits exemption. The broad reading includes it and requires liability. Both retain liability in the named ox case, but neither a blanket inference from omission nor mandatory inclusion follows. -/
namespace Talmud.NoDecisionFromTheTwoClauses
open Catalog

def words : List String := ["אלא", "מהא", "ליכא", "למשמע", "מינה:"]

abbrev supported894 (listed inScope selfPay liable : Bool) := (listed = true → liable = true) ∧ (inScope = true → liable = selfPay)
abbrev reading894 (scope liable : Bool) := supported894 true true true true ∧ supported894 false scope true liable

theorem textualCase (scope liable : Bool) :
    ((words.drop 0).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (reading894 scope liable ↔ (scope = true → liable = true)) := by
  refine ⟨by decide, ?_⟩
  cases scope <;> cases liable <;> decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ליכא", "למשמע", "מינה:"]) ∧
    (reading894 false false ∧ reading894 true true ∧ ¬ reading894 true false ∧ ¬ (∀ scope liable, reading894 scope liable → liable = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  exact Bool.noConfusion (h true true (by decide))

end Talmud.NoDecisionFromTheTwoClauses
