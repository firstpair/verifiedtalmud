import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44a:11. Limit the comparison to the services being discussed. Follow Rabbi Elazar’s reading under the challenge attributed to Rav Adda bar Ahava or transmitted anonymously from Rabbi Yosei’s teaching. Use the answer’s restricted sense of incense in the sanctuary. The incomplete negative read alone would require no withdrawal from the outer area at all. -/
namespace Talmud.ClearingTheSanctuary
open Catalog

def words : List String := ["הא", "קתני", "אלא", "שבהיכל", "פורשין", "בין", "בשעת", "הקטרה", "ובין", "שלא", "בשעת", "הקטרה", "ומבין", "האולם", "ולמזבח", "אין", "פורשין"]
def context44ap6 : List String := ["תנן", "התם", "פורשין", "מבין", "האולם", "ולמזבח", "בשעת", "הקטרה", "א\"ר", "אלעזר", "לא", "שנו", "אלא", "בשעת", "הקטרה", "דהיכל", "אבל", "בשעת", "הקטרה", "דלפני", "לפנים", "מהיכל", "פרשי", "מבין", "האולם", "ולמזבח", "לא", "פרשי"]
def context44ap7 : List String := ["מתיב", "רב", "אדא", "בר", "אהבה", "ואמרי", "לה", "כדי", "ר'", "יוסי", "אומר", "כשם", "שפורשין", "מבין", "האולם", "ולמזבח", "בשעת", "הקטרה", "כך", "פורשין", "בשעת", "מתן", "פר", "כהן", "משיח", "ופר", "העלם", "דבר", "של", "ציבור", "ושעירי", "עבודת", "כוכבים"]
def context44bp1 : List String := ["אלא", "בשעת", "הקטרה"]
def context44ap10 : List String := ["לא", "בשעת", "הקטרה", "דהיכל", "אי", "הכי", "הא", "מה", "מעלה", "ותו", "לא", "הא", "איכא", "הא", "מעלה", "דאילו", "מהיכל", "פרשי", "בין", "בשעת", "הקטר'", "דידיה", "בין", "בשעת", "הקטרה", "דלפני", "לפנים", "ואילו", "מבין", "האולם", "ולמזבח", "לא", "פרשי", "אלא", "בשעת", "הקטרה", "דהיכל"]


def clear (hall incense inner : Bool) :=
  if hall then true else incense && !inner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context44ap6.drop 9).take 1 = ["אלעזר"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context44ap7.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context44ap7.drop 9).take 2 = ["יוסי", "אומר"]) else
  false

theorem twoPlaces (i p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context44ap7.drop 5).take 3 = ["ואמרי", "לה", "כדי"] ∧
     (context44ap10.drop 33).take 4 = ["אלא", "בשעת", "הקטרה", "דהיכל"] ∧
     (words.drop 2).take 10 = ["אלא", "שבהיכל", "פורשין", "בין", "בשעת", "הקטרה", "ובין", "שלא", "בשעת", "הקטרה"]) ∧
    (clear true i p ≠ clear false i p ↔ i = false ∨ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem completionAcrossThePage (i p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context44bp1.drop 0).take 3 = ["אלא", "בשעת", "הקטרה"] ∧
     (context44ap10.drop 33).take 4 = ["אלא", "בשעת", "הקטרה", "דהיכל"] ∧
     (words.drop 12).take 5 = ["ומבין", "האולם", "ולמזבח", "אין", "פורשין"]) ∧
    (clear false i p = true ↔ i = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.ClearingTheSanctuary
