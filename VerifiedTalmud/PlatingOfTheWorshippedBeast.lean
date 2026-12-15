import VerifiedTalmud.Catalog
/-! 28b:3–4. The first flag marks that the animal’s coating is forbidden, the second that a lesser case is forbidden. Since a worshipped animal’s coating is forbidden, the animal itself should be forbidden all the more. The first flag marks that the worshipped animal is itself permitted, the second a stricter rule for its coating. Reversed, the animal is permitted and its coating too, unless the coating has a stricter rule. -/
namespace Talmud.PlatingOfTheWorshippedBeast
open Catalog

def paragraph3 : List String := ["מן", "הבקר", "להוציא", "את", "הנעבד", "והלא", "דין", "הוא", "ומה", "אתנן", "ומחיר", "שציפויין", "מותרין", "הן", "אסורין", "נעבד", "שציפויו", "אסור", "אינו", "דין", "שהוא", "אסור"]
def paragraph4 : List String := ["או", "חילוף", "ומה", "אתנן", "ומחיר", "שהן", "אסורין", "ציפוייהן", "מותרין", "נעבד", "שמותר", "יהא", "ציפויו", "מותר"]

def words : List String := paragraph3 ++ paragraph4
abbrev aFortiori (coatingForbidden lesserCaseForbidden : Bool) : Bool := coatingForbidden || lesserCaseForbidden
abbrev reversed (itselfPermitted coatingStrict : Bool) : Bool := itselfPermitted && !coatingStrict

theorem textualCase (x : Bool) :
    ((words.drop 15).take 7 = ["נעבד", "שציפויו", "אסור", "אינו", "דין", "שהוא", "אסור"]) ∧
    (aFortiori true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    ((words.drop 31).take 5 = ["נעבד", "שמותר", "יהא", "ציפויו", "מותר"]) ∧
    (reversed true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PlatingOfTheWorshippedBeast
