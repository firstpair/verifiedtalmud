import VerifiedTalmud.Catalog
/-! 49a:2–3. The flags record that the victim was a pursuer and that the killer could have stopped him by wounding a limb. Number the ribs in order as the verse and Rabbi Yoḥanan’s gloss do. The argument is that such precise aim shows he could have wounded instead. -/
namespace Talmud.JoabFifthRibDefense
open Catalog

def paragraph2 : List String := ["אתיוה", "ליואב", "דייניה", "אמר", "ליה", "מאי", "טעמא", "קטלתיה", "לאבנר", "אמר", "ליה", "גואל", "הדם", "דעשאל", "הואי", "עשאל", "רודף", "הוה", "אמר", "ליה", "היה", "לו", "להצילו", "באחד", "מאבריו"]
def paragraph3 : List String := ["אמר", "ליה", "לא", "יכיל", "ליה", "א\"ל", "השתא", "בדופן", "חמישית", "כיון", "ליה", "דכתיב", "(שמואל", "ב", "ב,", "כג)", "ויכהו", "אבנר", "באחרי", "החנית", "אל", "החומש", "וא\"ר", "יוחנן", "בדופן", "חמישית", "במקום", "שמרה", "וכבד", "תלויין", "בו", "באחד", "מאיבריו", "לא", "יכיל", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev justified (pursuer couldMaim : Bool) := pursuer && !couldMaim

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 1).take 1 = ["ליואב"]) else
  if p = «abner» then decide ((words.drop 8).take 1 = ["לאבנר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 48).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «abner» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["היה", "לו", "להצילו", "באחד", "מאבריו"]) ∧
    (justified true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Nat) :
    (inPassage «yoav» = true ∧
     inPassage «abner» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 2 = ["בדופן", "חמישית"]) ∧
    (r = 5 → r - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JoabFifthRibDefense
