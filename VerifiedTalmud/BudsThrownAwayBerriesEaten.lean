import VerifiedTalmud.Catalog
/-! 36b:13. The first flag says the part is a bud, the second that it is a berry. He threw away the berries and ate the buds, holding that only the berries are fruit for orla. Blessing 0 is “fruit of the tree”, 1 “fruit of the ground”. The first flag says the part counts as fruit for orla, the second that it grows on a tree. What is not fruit for orla is not fruit for blessings either, so the blessing is “fruit of the ground”. -/
namespace Talmud.BudsThrownAwayBerriesEaten
open Catalog

def words : List String := ["(והלכתא", "כמר", "בר", "רב", "אשי", "דזריק", "את", "האביונות", "ואכיל", "את", "הקפריסין", "ומדלגבי", "ערלה", "לאו", "פירא", "נינהו", "לגבי", "ברכות", "נמי", "לאו", "פירא", "נינהו", "ולא", "מברכינן", "עליה", "בורא", "פרי", "העץ", "אלא", "בורא", "פרי", "האדמה)"]

abbrev eats (bud berry : Bool) : Bool := bud && !berry
abbrev blessing (fruitForOrla tree : Bool) : Nat := if fruitForOrla && tree then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 1).take 4 = ["כמר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 5).take 6 = ["דזריק", "את", "האביונות", "ואכיל", "את", "הקפריסין"]) ∧
    (eats true false = true ∧ eats b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 22).take 6 = ["ולא", "מברכינן", "עליה", "בורא", "פרי", "העץ"]) ∧
    (blessing false t = 1) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BudsThrownAwayBerriesEaten
