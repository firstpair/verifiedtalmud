import VerifiedTalmud.Catalog
/-! 3a:1–2. Check the masculine possessive form cited in the answer. The inference rests on agreement with the proposed referent. Read up to as inclusive. For positive value both the cap and a smaller amount satisfy the bound, without asserting that every amount is imposed. -/
namespace Talmud.TheMasculineSuffixInThePenalty
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "אבהמה", "לא", "אעובר"]
def paragraph2 : List String := ["דיקא", "נמי", "דקתני", "קונסין", "אותו", "עד", "עשרה", "בדמיו", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2
abbrev valuation := paragraph2[7]?
abbrev withinCap (value charge : Nat) : Prop := charge ≤ 10 * value

theorem textualCase  :
    ((words.drop 0).take 5 = ["מאי", "לאו", "אבהמה", "לא", "אעובר"] ∧
     (words.drop 8).take 5 = ["קונסין", "אותו", "עד", "עשרה", "בדמיו"]) ∧
    (valuation = some "בדמיו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Nat) :
    ((words.drop 13).take 2 = ["שמע", "מינה"]) ∧
    (0 < v → withinCap v (10*v) ∧ withinCap v (9*v) ∧ ¬ withinCap v (10*v+1)) := by
  refine ⟨by decide, ?_⟩
  unfold withinCap; omega

end Talmud.TheMasculineSuffixInThePenalty
