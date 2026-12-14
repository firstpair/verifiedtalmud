import VerifiedTalmud.Catalog
/-! 13b:4–6. The first flag marks a man led out in chains (or setting out by sea or caravan), the second one dangerously ill, the third Rabbi Shimon Shezuri’s view. One in such danger need not say give. With the flags as above: he adds the dangerously ill; on the first view the ill man is not included. Rav Ashi questions whether the mishna follows him. -/
namespace Talmud.ShezuriAndTheDangerouslyIll
open Catalog

def paragraph4 : List String := ["דתנן", "בראשונה", "היו", "אומרים", "היוצא", "בקולר", "ואמר", "כתבו", "גט", "לאשתי", "הרי", "אלו", "יכתבו", "ויתנו", "חזרו", "לומר", "אף", "המפרש", "והיוצא", "בשיירא"]
def paragraph5 : List String := ["רבי", "שמעון", "שזורי", "אומר", "אף", "המסוכן"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "אשי", "ומאן", "נימא", "לן", "דמתני'", "רבי", "שמעון", "שזורי", "היא", "דלמא", "רבנן", "היא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev givesWithoutGive (inDanger ill shezuriView : Bool) := inDanger || (ill && shezuriView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 20).take 4 = ["רבי", "שמעון", "שזורי", "אומר"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 6 = ["היוצא", "בקולר", "ואמר", "כתבו", "גט", "לאשתי"]) ∧
    (givesWithoutGive true i s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 6 = ["רבי", "שמעון", "שזורי", "אומר", "אף", "המסוכן"]) ∧
    (givesWithoutGive false true true = true ∧ givesWithoutGive false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShezuriAndTheDangerouslyIll
