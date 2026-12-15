import VerifiedTalmud.Catalog
/-! 42a:12–13. Model only Rav’s two cited stages. The opening stage has a distinctive reason which need not apply to completion. Completion has its own distinguishing feature. Compare the restricted reading with Rav’s two explicit requirements. -/
namespace Talmud.TwoIndependentAttentionRequirements
open Catalog

def paragraph12 : List String := ["ורב", "חד", "בשחיטה", "וחד", "בשריפה"]
def paragraph13 : List String := ["וצריכא", "דאי", "כתב", "רחמנא", "בשחיטה", "משום", "דתחילת", "עבודה", "היא", "אבל", "שריפה", "אימא", "לא", "צריכא", "ואי", "כתב", "רחמנא", "בשריפה", "משום", "דהשתא", "הוא", "דמתכשרא", "פרה", "אבל", "שחיטה", "אימא", "לא", "צריכא"]

def words : List String := paragraph12 ++ paragraph13
inductive Stage where | initial | completion deriving DecidableEq
abbrev required (first last : Bool) : Stage → Bool | .initial => first | .completion => last

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (s : Stage) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 4 = ["חד", "בשחיטה", "וחד", "בשריפה"] ∧
     (words.drop 10).take 4 = ["משום", "דתחילת", "עבודה", "היא"]) ∧
    ((required true true s ≠ required true false s) ↔ s = .completion) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Stage) :
    (inPassage «rav» = true ∧
     (words.drop 23).take 5 = ["משום", "דהשתא", "הוא", "דמתכשרא", "פרה"] ∧
     (words.drop 28).take 5 = ["אבל", "שחיטה", "אימא", "לא", "צריכא"]) ∧
    ((required true true s ≠ required false true s) ↔ s = .initial) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoIndependentAttentionRequirements
