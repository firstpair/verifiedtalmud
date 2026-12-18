import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4a:5–6. Both forbid leaven by Torah law only from the sixth hour on, so the Gemara asks why not search at six. They are the Tannaim Rabbi Yehuda (bar Ilai) and Rabbi Meir. The first flag marks the vigilant, the second the morning. As Abraham rose early in the morning, the vigilant would search in the morning; the definition links the two. -/
namespace Talmud.SearchAtTheSixthHourOrInTheMorning
open Catalog

def paragraph5 : List String := ["והשתא", "דקיימא", "לן", "דלכולי", "עלמא", "אור", "אורתא", "הוא", "מכדי", "בין", "לרבי", "יהודה", "ובין", "לר'", "מאיר", "חמץ", "אינו", "אסור", "אלא", "משש", "שעות", "ולמעלה", "ונבדוק", "בשית"]
def paragraph6 : List String := ["וכי", "תימא", "זריזין", "מקדימין", "למצות", "נבדוק", "מצפרא", "דכתיב", "(ויקרא", "יב,", "ג)", "וביום", "השמיני", "ימול", "בשר", "ערלתו", "ותניא", "כל", "היום", "כולו", "כשר", "למילה", "אלא", "שזריזין", "מקדימים", "למצות", "שנאמר", "(בראשית", "כב,", "ג)", "וישכם", "אברהם", "בבקר"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenFrom (yehudaView meirView : Nat) : Nat := min yehudaView meirView
abbrev searchEarly (vigilant morning : Bool) : Bool := vigilant && morning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["מאיר"]) else
  if p = «abraham» then decide ((words.drop 55).take 1 = ["אברהם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaac» then decide ((paragraph6.drop 27).take 6 = ["(בראשית", "כב,", "ג)", "וישכם", "אברהם", "בבקר"]) else
  false

theorem textualCase (n : Nat) :
    (participant «isaac» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 15).take 7 = ["חמץ", "אינו", "אסור", "אלא", "משש", "שעות", "ולמעלה"]) ∧
    (forbiddenFrom 6 6 = n → n = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  simp [forbiddenFrom] at h
  omega

theorem consequence (m : Bool) :
    (participant «isaac» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 54).take 3 = ["וישכם", "אברהם", "בבקר"]) ∧
    (searchEarly true m = m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SearchAtTheSixthHourOrInTheMorning
