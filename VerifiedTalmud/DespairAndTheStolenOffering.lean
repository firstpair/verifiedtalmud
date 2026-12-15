import VerifiedTalmud.Catalog
/-! 66b:3–4. The first flag marks after the owner’s despair, the second a case that is obvious. Before despair the item is plainly not his, so the verse is needless. The first flag marks despair, the second a change in the item. If the verse speaks after despair, despair alone does not acquire. -/
namespace Talmud.DespairAndTheStolenOffering
open Catalog

def paragraph3 : List String := ["איתיבי'", "אביי", "לרבה", "(ויקרא", "א,", "ג)", "קרבנו", "ולא", "הגזול", "היכי", "דמי", "אילימא", "לפני", "יאוש", "למה", "לי", "קרא", "פשיטא"]
def paragraph4 : List String := ["אלא", "לאו", "לאחר", "יאוש", "ש\"מ", "יאוש", "לא", "קני"]

def words : List String := paragraph3 ++ paragraph4
abbrev verseTeaches (afterDespair obvious : Bool) : Bool := afterDespair || !obvious
abbrev acquires (despair change : Bool) : Bool := despair && change

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["איתיבי'", "אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["לרבה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 6 = ["לפני", "יאוש", "למה", "לי", "קרא", "פשיטא"]) ∧
    (verseTeaches false true = false ∧ verseTeaches true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 22).take 4 = ["ש\"מ", "יאוש", "לא", "קני"]) ∧
    (acquires d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DespairAndTheStolenOffering
