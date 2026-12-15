import VerifiedTalmud.Catalog
/-! 80b:1. For this dough use three findings. The peck marks leave the possible transfer of impurity unsettled. For the alternatives considered here eating requires a finding of purity and burning requires established impurity. -/
namespace Talmud.SuspensionOfThePeckedDough
open Catalog

def words : List String := ["נקורים", "נקורים", "בעיסה", "תולין", "לא", "אוכלין", "ולא", "שורפין"]

inductive Finding where | pure | uncertain | impure deriving DecidableEq
open Finding
abbrev eat (f : Finding) := f = pure
abbrev burn (f : Finding) := f = impure

theorem textualCase  :
    ((words.drop 0).take 4 = ["נקורים", "נקורים", "בעיסה", "תולין"]) ∧
    (uncertain ≠ pure ∧ uncertain ≠ impure) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Finding) :
    ((words.drop 4).take 4 = ["לא", "אוכלין", "ולא", "שורפין"]) ∧
    ((¬ eat f ∧ ¬ burn f) ↔ f = uncertain) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SuspensionOfThePeckedDough
