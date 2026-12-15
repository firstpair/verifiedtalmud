import VerifiedTalmud.Catalog
/-! 7b:6–7. The first flag marks that it fell into a judge’s hands, the second Rabbi Yosei’s view. On his view such a note is never returned; the Rabbis leave it in its presumption. On the Rabbis’ view the note is returned, which now contradicts the Rabbis elsewhere. -/
namespace Talmud.NoteThatFellToAJudge
open Catalog

def paragraph6 : List String := ["איפוך", "נפל", "ליד", "דיין", "לא", "יוציאו", "עולמית", "דברי", "רבי", "יוסי", "וחכ\"א", "הרי", "הוא", "בחזקתו"]
def paragraph7 : List String := ["אי", "הכי", "קשיא", "דרבנן", "אדרבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev returned (fellToJudge yosei : Bool) : Bool := !(fellToJudge && yosei)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (j y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 9 = ["נפל", "ליד", "דיין", "לא", "יוציאו", "עולמית", "דברי", "רבי", "יוסי"]) ∧
    (returned j y = false ↔ j = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 5 = ["אי", "הכי", "קשיא", "דרבנן", "אדרבנן"]) ∧
    (returned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoteThatFellToAJudge
