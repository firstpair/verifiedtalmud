import VerifiedTalmud.Catalog
/-! 21a:18. Count simultaneous readers. This test tracks the two affirmative examples without ruling on larger groups. Disjoint groups contribute their full counts to the same reading. -/
namespace Talmud.OneOrTwoReadingTogether
open Catalog

def words : List String := ["קראה", "אחד", "קראוה", "שנים", "יצאו", "וכו':"]

abbrev stated2009 (n : Nat) := n = 1 ∨ n = 2

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["קראה", "אחד", "קראוה", "שנים", "יצאו"]) ∧
    ((stated2009 n ∧ stated2009 (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold stated2009
  omega

theorem consequence (a b : Nat) :
    ((words.drop 2).take 3 = ["קראוה", "שנים", "יצאו"]) ∧
    (a > 0 → b > 0 → (stated2009 (a+b) ↔ a = 1 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold stated2009
  omega

end Talmud.OneOrTwoReadingTogether
