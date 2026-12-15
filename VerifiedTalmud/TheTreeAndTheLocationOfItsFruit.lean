import VerifiedTalmud.Catalog
/-! 31a:4. Use two abstract places. The counterexample separates the obvious tree reading from the additional claim about the fruits. Hold the tree’s location fixed. The remaining condition is exactly that the fruit is there as well. -/
namespace Talmud.TheTreeAndTheLocationOfItsFruit
open Catalog

def words : List String := ["קרי", "עליה", "(קהלת", "יא,", "ג)", "מקום", "שיפול", "העץ", "שם", "יהו", "שם", "יהו", "ס\"ד", "אלא", "שם", "יהו", "פירותיו"]

abbrev atFall72 (fall tree fruit : Nat) := tree = fall ∧ fruit = fall

theorem textualCase  :
    ((words.drop 5).take 5 = ["מקום", "שיפול", "העץ", "שם", "יהו"] ∧
     (words.drop 10).take 7 = ["שם", "יהו", "ס\"ד", "אלא", "שם", "יהו", "פירותיו"]) ∧
    (¬ atFall72 0 0 1 ∧ atFall72 0 0 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p q : Nat) :
    ((words.drop 13).take 4 = ["אלא", "שם", "יהו", "פירותיו"]) ∧
    (atFall72 p p q ↔ q = p) := by
  refine ⟨by decide, ?_⟩
  unfold atFall72
  omega

end Talmud.TheTreeAndTheLocationOfItsFruit
