import VerifiedTalmud.Catalog
/-! 28a:5–6. Assume the person was alive at departure and there is no evidence of death. Isolate the presumption from other requirements. Compare a stricter hypothetical rule, excluding contradictory evidence. -/
namespace Talmud.ThreeUsesOfPresumedLife
open Catalog

def paragraph5 : List String := ["מתני׳", "המביא", "גט", "והניחו", "זקן", "או", "חולה", "נותן", "לה", "בחזקת", "שהוא", "קיים"]
def paragraph6 : List String := ["בת", "ישראל", "הנשואה", "לכהן", "והלך", "בעלה", "למדינת", "הים", "אוכלת", "בתרומה", "בחזקת", "שהוא", "קיים", "השולח", "חטאתו", "ממדינת", "הים", "מקריבין", "אותה", "בחזקת", "שהוא", "קיים:"]

def words : List String := paragraph5 ++ paragraph6
inductive Act where | delivery | teruma | offering deriving DecidableEq
abbrev mayProceed (a : Act) (deathKnown aliveConfirmed : Bool) := match a with | .delivery | .teruma | .offering => aliveConfirmed || !deathKnown

theorem textualCase (a : Act) :
    ((words.drop 7).take 5 = ["נותן", "לה", "בחזקת", "שהוא", "קיים"] ∧
     (words.drop 20).take 5 = ["אוכלת", "בתרומה", "בחזקת", "שהוא", "קיים"] ∧
     (words.drop 29).take 5 = ["מקריבין", "אותה", "בחזקת", "שהוא", "קיים:"]) ∧
    (mayProceed a false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Act) (d c : Bool) :
    ((words.drop 9).take 3 = ["בחזקת", "שהוא", "קיים"] ∧
     (words.drop 31).take 3 = ["בחזקת", "שהוא", "קיים:"]) ∧
    (¬ (d = true ∧ c = true) → (mayProceed a d c ≠ c ↔ d = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> cases c <;> decide

end Talmud.ThreeUsesOfPresumedLife
