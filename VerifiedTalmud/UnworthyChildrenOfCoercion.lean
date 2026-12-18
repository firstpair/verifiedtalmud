import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 100b:14–15. A man may not force his wife even for the conjugal mitzva (Proverbs 19:2). The flags mark the mitzva and coercion. He cites Rav Asi, whom the catalog cannot settle between its two Rav Assi entries. One who forces his wife will have unworthy children; Rav Ika bar Ḥinnana cites “a soul without knowledge is not good”. The flags mark coercion and consent. -/
namespace Talmud.UnworthyChildrenOfCoercion
open Catalog

def paragraph14 : List String := ["ואמר", "רמי", "בר", "חמא", "אמר", "רב", "אסי", "אסור", "לאדם", "שיכוף", "אשתו", "לדבר", "מצוה", "שנאמר", "ואץ", "ברגלים", "חוטא"]
def paragraph15 : List String := ["וא\"ר", "יהושע", "בן", "לוי", "כל", "הכופה", "אשתו", "לדבר", "מצוה", "הווין", "לו", "בנים", "שאינן", "מהוגנין", "אמר", "רב", "איקא", "בר", "חיננא", "מאי", "קראה", "(משלי", "יט,", "ב)", "גם", "בלא", "דעת", "נפש", "לא", "טוב"]

def words : List String := paragraph14 ++ paragraph15
abbrev permitted (_forMitzva coerced : Bool) : Bool := !coerced
abbrev worthyChildren (coerced consented : Bool) : Bool := consented && !coerced

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 18).take 3 = ["יהושע", "בן", "לוי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-ika-b-hinnana» then decide ((paragraph15.drop 15).take 4 = ["רב", "איקא", "בר", "חיננא"]) else
  false

theorem textualCase (m : Bool) :
    (participant «rav-ika-b-hinnana» = true) ∧
    ((inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 7).take 6 = ["אסור", "לאדם", "שיכוף", "אשתו", "לדבר", "מצוה"]) ∧
    (permitted m true = false ∧ permitted m false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (participant «rav-ika-b-hinnana» = true) ∧
    ((inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 5 = ["הווין", "לו", "בנים", "שאינן", "מהוגנין"]) ∧
    (worthyChildren true c = false ∧ worthyChildren false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UnworthyChildrenOfCoercion
