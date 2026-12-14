import VerifiedTalmud.Catalog
/-! 45b:13–15. The flags mark that the idols were first smashed and that the land was conquered. The double verb means: smash them, conquer, and only then destroy them completely. The flags mark that one is uprooting an idol and that traces of it remain. The Rabbis take this from the double verb, Rabbi Yosei from “destroy their name”. -/
namespace Talmud.UprootingTheIdolsTraces
open Catalog

def paragraph13 : List String := ["ור'", "יוסי", "בר'", "יהודה", "האי", "סברא", "מנא", "ליה", "נפקא", "ליה", "(דברים", "יב,", "ב)", "מאבד", "תאבדון", "אבד", "ואח\"כ", "תאבדון"]
def paragraph14 : List String := ["ורבנן", "הא", "מיבעי", "ליה", "לעוקר", "עבודת", "כוכבים", "שצריך", "לשרש", "אחריה"]
def paragraph15 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "לשרש", "אחריה", "מנא", "ליה", "נפקא", "ליה", "(דברים", "יב,", "ג)", "מואבדתם", "את", "שמם", "מן", "המקום", "ההוא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev fullyDestroyed (smashedFirst conquered : Bool) : Bool := smashedFirst && conquered
abbrev mustRootOut (uprooting tracesRemain : Bool) : Bool := uprooting && tracesRemain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 0).take 5 = ["ור'", "יוסי", "בר'", "יהודה", "האי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 15).take 3 = ["אבד", "ואח\"כ", "תאבדון"]) ∧
    (fullyDestroyed s false = false ∧ fullyDestroyed true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (u t : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 22).take 6 = ["לעוקר", "עבודת", "כוכבים", "שצריך", "לשרש", "אחריה"]) ∧
    (mustRootOut true true = true ∧ mustRootOut false t = false ∧ mustRootOut u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases t <;> decide

end Talmud.UprootingTheIdolsTraces
