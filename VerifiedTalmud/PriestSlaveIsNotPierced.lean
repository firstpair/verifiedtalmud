import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21b:11–13. The first flag marks the definite article, the second a large awl. As Rava read “the sciatic nerve” as the special nerve of the thigh, “the awl” means the special, large awl. The first flag marks a priest, the second a slave who wishes to stay. Piercing would blemish him; Rabba bar Rav Sheila cites “and he shall return to his family”, that is, to his family’s status, so he is not pierced. -/
namespace Talmud.PriestSlaveIsNotPierced
open Catalog

def paragraph11 : List String := ["אמר", "מר", "המרצע", "להביא", "מרצע", "הגדול", "מאי", "משמע", "כדאמר", "רבא", "(בראשית", "לב,", "לג)", "הירך", "המיומנת", "שבירך", "ה\"נ", "המרצע", "מיוחד", "שבמרצעין:"]
def paragraph12 : List String := ["א\"ר", "אלעזר", "יודן", "בריבי", "היה", "דורש", "כשהן", "רוצעין", "אין", "רוצעין", "אלא", "במילתא", "וחכ\"א", "אין", "עבד", "עברי", "כהן", "נרצע", "מפני", "שנעשה", "בעל", "מום", "ויעשה", "בעל", "מום", "אמר", "רבה", "בר", "רב", "שילא", "אמר", "קרא", "(ויקרא", "כה,", "מא)", "ושב", "אל", "משפחתו", "למוחזק", "שבמשפחתו"]
def paragraph13 : List String := ["איבעיא", "להו", "עבד", "עברי", "כהן", "מהו", "שימסור", "לו", "רבו", "שפחה", "כנענית", "חידוש", "הוא", "לא", "שנא", "כהנים", "ול\"ש", "ישראל"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev qualifiesAwl (definiteArticle large : Bool) := !definiteArticle || large
abbrev mayPierce (priest wantsToStay : Bool) := wantsToStay && !priest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["כדאמר", "רבא"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 45).take 5 = ["אמר", "רבה", "בר", "רב", "שילא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph12.drop 1).take 1 = ["אלעזר"]) else
  if p = «yudan-the-distinguished» then decide ((paragraph12.drop 2).take 2 = ["יודן", "בריבי"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «yudan-the-distinguished» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 17).take 3 = ["המרצע", "מיוחד", "שבמרצעין:"]) ∧
    (qualifiesAwl true true = true ∧ qualifiesAwl true false = false ∧ qualifiesAwl false l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «yudan-the-distinguished» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 55).take 3 = ["ושב", "אל", "משפחתו"]) ∧
    (mayPierce true w = false ∧ mayPierce false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PriestSlaveIsNotPierced
