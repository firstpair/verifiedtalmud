import VerifiedTalmud.Catalog
/-! 28b:7. Ravina juxtaposes the two alternatives. The model is restricted to those two categories. The order is textual. Membership is independent of being first. -/
namespace Talmud.RavinasTwoAlternativesInLeviticus
open Catalog

def words : List String := ["רבינא", "אמר", "אפילו", "מקרא", "נמי", "לא", "קרא", "דכתיב", "(ויקרא", "ג,", "ז\\יב)", "אם", "כבש", "אם", "עז:"]

inductive Animal58 where | lamb | goat deriving DecidableEq
open Animal58
abbrev options58 := [lamb,goat]
abbrev earlier58 (a b : Animal58) := options58.idxOf a < options58.idxOf b

theorem textualCase (a : Animal58) :
    ((words.drop 11).take 4 = ["אם", "כבש", "אם", "עז:"]) ∧
    (a ∈ options58) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 11).take 4 = ["אם", "כבש", "אם", "עז:"]) ∧
    (earlier58 lamb goat ∧ goat ∈ options58 ∧ ¬ earlier58 goat lamb) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinasTwoAlternativesInLeviticus
