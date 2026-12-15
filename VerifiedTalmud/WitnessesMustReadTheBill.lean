import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:17–18. The first flag marks the two witnesses, the second that the bill is given before them. Witnesses before whom a bill of divorce is given must read it. Plain Ravina is entered as ravina-(i). The first flag marks that they read it before delivery, the second that he then put it under his arm and took it out. One might think he exchanged it, so it must be read again; a bill never read must be read in any case. -/
namespace Talmud.WitnessesMustReadTheBill
open Catalog

def paragraph17 : List String := ["אמר", "רבינא", "אמר", "לי", "אמימר", "הכי", "אמר", "מרימר", "משמיה", "דרב", "דימי", "הני", "בי", "תרי", "דיהיב", "גיטא", "קמייהו", "צריכי", "למיקרייה", "מיתיבי", "ה\"ז", "גיטך", "ונטלתו", "וזרקתו", "לים", "או", "לאור", "או", "לכל", "דבר", "האבד", "וחזר", "ואמר", "שטר", "פסים", "הוא", "שטר", "אמנה", "הוא", "מגורשת", "ולא", "כל", "הימנו", "לאוסרה", "ואי", "אמרת", "צריכי", "למיקרייה", "בתר", "דקריוה", "מי", "מצי", "אמר", "לה", "הכי"]
def paragraph18 : List String := ["לא", "צריכא", "דבתר", "דקריוה", "עייליה", "לבי", "ידיה", "ואפקיה", "מהו", "דתימא", "חלופי", "חלפיה", "קמ\"ל"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustRead (witnesses deliveredBefore : Bool) : Bool := witnesses && deliveredBefore
abbrev needsRereading (readBefore hidden : Bool) : Bool := !readBefore || hidden

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «amemar» then decide ((words.drop 4).take 1 = ["אמימר"]) else
  if p = «mareimar» then decide ((words.drop 7).take 1 = ["מרימר"]) else
  if p = «rav-dimi» then decide ((words.drop 9).take 2 = ["דרב", "דימי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 11).take 8 = ["הני", "בי", "תרי", "דיהיב", "גיטא", "קמייהו", "צריכי", "למיקרייה"]) ∧
    (mustRead true d = d ∧ mustRead false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «amemar» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 57).take 6 = ["דבתר", "דקריוה", "עייליה", "לבי", "ידיה", "ואפקיה"]) ∧
    (needsRereading true h = h ∧ needsRereading false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WitnessesMustReadTheBill
