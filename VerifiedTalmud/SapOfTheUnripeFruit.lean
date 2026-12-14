import VerifiedTalmud.Catalog
/-! 35b:4–5. Sap sources: 0 leaves, 1 roots, 2 the unripe fruit. Rabbi Yehoshua disputes only the sap of the tree, not that of the fruit. Curdling with sap of leaves or roots is permitted and with sap of unripe fruit forbidden, because it is fruit; the flag takes his view. -/
namespace Talmud.SapOfTheUnripeFruit
open Catalog

def paragraph4 : List String := ["אפי'", "תימא", "ר'", "יהושע", "עד", "כאן", "לא", "פליג", "ר'", "יהושע", "עליה", "דר\"א", "אלא", "בקטפא", "דגוזא", "אבל", "בקטפא", "דפירא", "מודי"]
def paragraph5 : List String := ["והיינו", "דתנן", "א\"ר", "יהושע", "שמעתי", "בפירוש", "שהמעמיד", "בשרף", "העלין", "ובשרף", "העיקרין", "מותר", "בשרף", "הפגין", "אסור", "מפני", "שהוא", "פירי"]

def words : List String := paragraph4 ++ paragraph5
abbrev curdlingPermitted (sapSource : Nat) (yehoshuaView : Bool) : Bool := yehoshuaView && sapSource ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 4 = ["אבל", "בקטפא", "דפירא", "מודי"]) ∧
    (curdlingPermitted 2 true = false ∧ curdlingPermitted 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 5 = ["בשרף", "העלין", "ובשרף", "העיקרין", "מותר"]) ∧
    (curdlingPermitted 1 true = true ∧ curdlingPermitted 2 y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SapOfTheUnripeFruit
