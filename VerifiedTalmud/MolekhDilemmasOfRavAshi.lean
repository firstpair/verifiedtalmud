import VerifiedTalmud.Catalog
/-! 64b:5–6. Rav Ashi asks about a blind child, a sleeping child, and a son’s or daughter’s child: three cases. The first flag marks one’s own child, the second a grandchild. The baraita derives liability for a grandchild from “of his offspring”, so either suffices. -/
namespace Talmud.MolekhDilemmasOfRavAshi
open Catalog

def paragraph5 : List String := ["בעי", "רב", "אשי", "העבירו", "סומא", "מהו", "ישן", "מהו", "בן", "בנו", "ובן", "בתו", "מהו"]
def paragraph6 : List String := ["תפשוט", "מיהא", "חדא", "דתניא", "(ויקרא", "כ,", "ג)", "כי", "מזרעו", "נתן", "למולך", "מה", "ת\"ל", "לפי", "שנאמר", "לא", "ימצא", "בך", "מעביר", "בנו", "ובתו", "באש", "אין", "לי", "אלא", "בנו", "ובתו", "בן", "בנו", "ובן", "בתו", "מנין", "ת\"ל", "(ויקרא", "כ,", "ד)", "בתתו", "מזרעו"]

def words : List String := paragraph5 ++ paragraph6
abbrev dilemmas (p : Person) : Nat := if p = «rav-ashi» then 3 else 0
abbrev liableMolekh (child grandchild : Bool) : Bool := child || grandchild

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 13 = ["בעי", "רב", "אשי", "העבירו", "סומא", "מהו", "ישן", "מהו", "בן", "בנו", "ובן", "בתו", "מהו"]) ∧
    (dilemmas «rav-ashi» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c g : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 35).take 10 = ["אין", "לי", "אלא", "בנו", "ובתו", "בן", "בנו", "ובן", "בתו", "מנין"]) ∧
    (liableMolekh c g = false ↔ c = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.MolekhDilemmasOfRavAshi
