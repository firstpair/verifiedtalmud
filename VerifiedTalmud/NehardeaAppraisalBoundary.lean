import VerifiedTalmud.Catalog
/-! 16b:11. Compare Amemar’s indefinite return with the Nehardean year, taking the end of month twelve as included. Starting within the first twelve months, exactly a delay greater than the remaining balance loses the shorter window. -/
namespace Talmud.NehardeaAppraisalBoundary
open Catalog

def words : List String := ["אמר", "רבא", "והני", "לאו", "בני", "פרעון", "נינהו", "והא", "אמרי", "נהרדעי", "שומא", "הדר", "עד", "תריסר", "ירחי", "שתא", "ואמר", "אמימר", "אנא", "מנהרדעא", "אנא", "וסבירא", "לי", "דשומא", "הדר", "לעולם"]

def returnable (indefinite : Bool) (month : Nat) := month ≤ (if indefinite then month else 12)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «amemar» then decide ((words.drop 17).take 1 = ["אמימר"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rava» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 10).take 6 = ["שומא", "הדר", "עד", "תריסר", "ירחי", "שתא"] ∧
     (words.drop 23).take 3 = ["דשומא", "הדר", "לעולם"]) ∧
    ((returnable true m ∧ ¬ returnable false m) ↔ 13 ≤ m) := by
  refine ⟨by decide, ?_⟩
  unfold returnable
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem consequence (m delay : Nat) :
    (inPassage «rava» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 12).take 4 = ["עד", "תריסר", "ירחי", "שתא"] ∧
     (words.drop 25).take 1 = ["לעולם"]) ∧
    (m ≤ 12 → (¬ returnable false (m + delay) ↔ 12 - m < delay)) := by
  refine ⟨by decide, ?_⟩
  unfold returnable
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

end Talmud.NehardeaAppraisalBoundary
