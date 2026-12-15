import VerifiedTalmud.Catalog
/-! 47b:10–11. Compare the word introducing the Ruth quotation with the same word ending the next instruction, retaining its punctuation. Model immediacy as zero discretionary delay on an ordered timeline and assume readiness. -/
namespace Talmud.TwoImmediateTransitionsInConversion
open Catalog

def paragraph10 : List String := ["מיד", "ותרא", "כי", "מתאמצת", "היא", "וגו':"]
def paragraph11 : List String := ["קיבל", "מלין", "אותו", "מיד:", "מ\"ט", "שהויי", "מצוה", "לא", "משהינן:"]

def words : List String := paragraph10 ++ paragraph11
abbrev immediacy := (paragraph10 ++ paragraph11).filter (fun w => w = "מיד" || w = "מיד:")
abbrev delay (accepted performed : Nat) := performed - accepted

theorem textualCase  :
    ((words.drop 0).take 5 = ["מיד", "ותרא", "כי", "מתאמצת", "היא"] ∧
     (words.drop 6).take 4 = ["קיבל", "מלין", "אותו", "מיד:"]) ∧
    (immediacy = ["מיד","מיד:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a p : Nat) :
    ((words.drop 11).take 4 = ["שהויי", "מצוה", "לא", "משהינן:"]) ∧
    (a ≤ p → (delay a p = 0 ↔ p = a)) := by
  refine ⟨by decide, ?_⟩
  unfold delay; omega

end Talmud.TwoImmediateTransitionsInConversion
