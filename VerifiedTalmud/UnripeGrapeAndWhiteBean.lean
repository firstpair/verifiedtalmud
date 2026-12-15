import VerifiedTalmud.Catalog
/-! 36b:10. The number counts his three terms, the flag that they name one stage. An unripe grape, a grape kernel and a white bean are one stage. The first flag marks a literal bean, the second the size of a bean. It is not a bean but the size of a white bean. -/
namespace Talmud.UnripeGrapeAndWhiteBean
open Catalog

def words : List String := ["ואמר", "רב", "אסי", "הוא", "בוסר", "הוא", "גרוע", "הוא", "פול", "הלבן", "פול", "הלבן", "ס\"ד", "אלא", "אימא", "שיעורו", "כפול", "הלבן", "מאן", "שמעת", "ליה", "דאמר", "בוסר", "אין", "סמדר", "לא", "רבנן", "וקתני", "שאר", "כל", "האילנות", "משיוציאו"]

abbrev equated (terms : Nat) (oneStage : Bool) : Nat := if oneStage then 1 else terms
abbrev reading (literalBean sizeLikeBean : Bool) : Bool := !literalBean && sizeLikeBean

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     (words.drop 3).take 7 = ["הוא", "בוסר", "הוא", "גרוע", "הוא", "פול", "הלבן"]) ∧
    (equated 3 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-assi» = true ∧
     (words.drop 13).take 5 = ["אלא", "אימא", "שיעורו", "כפול", "הלבן"]) ∧
    (reading false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnripeGrapeAndWhiteBean
