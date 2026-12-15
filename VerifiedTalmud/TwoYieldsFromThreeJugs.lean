import VerifiedTalmud.Catalog
/-! 97b:7–8. Count half jugs and subtract the three jugs of input water from each stated output. True denotes acknowledged wine, false a dispute, and none a yield outside these two examples. -/
namespace Talmud.TwoYieldsFromThreeJugs
open Catalog

def paragraph7 : List String := ["אי", "למעוטי", "מגולה", "סכנה", "היא"]
def paragraph8 : List String := ["אי", "למעוטי", "של", "שמרים", "היכי", "דמי", "אי", "דרמא", "תלתא", "ואתא", "ארבעה", "חמרא", "מעליא", "הוא", "אי", "דרמא", "תלתא", "ואתא", "תלתא", "ופלגא", "פלוגתא", "דרבנן", "ואחרים", "היא"]

def words : List String := paragraph7 ++ paragraph8
abbrev gain (yieldHalf : Nat) := yieldHalf - 6
abbrev classification (yieldHalf : Nat) : Option Bool := if yieldHalf = 8 then some true else if yieldHalf = 7 then some false else none

theorem textualCase  :
    ((words.drop 11).take 5 = ["אי", "דרמא", "תלתא", "ואתא", "ארבעה"] ∧
     (words.drop 19).take 6 = ["אי", "דרמא", "תלתא", "ואתא", "תלתא", "ופלגא"]) ∧
    (gain 8 = 2 * gain 7 ∧ gain 7 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 16).take 3 = ["חמרא", "מעליא", "הוא"] ∧
     (words.drop 25).take 4 = ["פלוגתא", "דרבנן", "ואחרים", "היא"]) ∧
    (classification n = some false ↔ gain n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold classification gain
  split <;> simp_all <;> omega

end Talmud.TwoYieldsFromThreeJugs
