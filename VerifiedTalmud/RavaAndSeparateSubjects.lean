import VerifiedTalmud.Catalog
/-! Rava’s question begins at the end of 74b and continues in 75a:1. Under the two-clause reading, one positive instance suffices even if another clause concerns a different subject. The conclusion distinguishes subjects. Compare requiring both clauses to concern teruma with requiring at least one. Rava is named at Yevamot 74b:18. -/
namespace Talmud.RavaAndSeparateSubjects
open Catalog

def earlier : List String := ["אמר", "רבא", "ולא"]
def later : List String := ["והכתיב", "(ויקרא", "יב,", "ד)", "בכל", "קדש", "לא", "תגע", "לרבות", "התרומה", "אלא", "קרא", "מילי", "מילי", "קא", "חשיב"]

abbrev cited1877 (p : Person) := p = «rava» ∧ earlier = ["אמר","רבא","ולא"]
abbrev covers1877 (one another : Bool) := one || another

theorem textualCase (a b : Bool) :
    (cited1877 «rava» ∧ later.take 1 = ["והכתיב"] ∧ (later.drop 8).take 2 = ["לרבות","התרומה"]) ∧
    ((covers1877 a b = true ∧ b = false) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (cited1877 «rava» ∧ later.drop 10 = ["אלא","קרא","מילי","מילי","קא","חשיב"]) ∧
    (covers1877 a b ≠ (a && b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavaAndSeparateSubjects
