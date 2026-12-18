import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 24b:7–8. A true flag means it would feed a rumor. The flags mark the days of David, of Solomon and of the Messiah. -/
namespace Talmud.NoConvertsInGoodTimes
open Catalog

def paragraph7 : List String := ["אי", "הכי", "לכתחלה", "נמי", "משום", "דרב", "אסי", "דאמר", "רב", "אסי", "(משלי", "ד,", "כד)", "הסר", "ממך", "עקשות", "פה", "ולזות", "שפתים", "וגו'"]
def paragraph8 : List String := ["ת\"ר", "אין", "מקבלין", "גרים", "לימות", "המשיח", "כיוצא", "בו", "לא", "קבלו", "גרים", "לא", "בימי", "דוד", "ולא", "בימי", "שלמה", "א\"ר", "אליעזר", "מאי", "קרא", "(ישעיהו", "נד,", "טו)", "הן", "גור", "יגור", "אפס", "מאותי", "מי", "גר", "אתך", "עליך", "יפול", "אבל", "אידך", "לא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev advisable (rumor : Bool) := !rumor
abbrev accepted (david solomon messiah : Bool) := !(david || solomon || messiah)

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 6).take 1 = ["אסי"]) else
  if p = «king-david» then decide ((words.drop 33).take 1 = ["דוד"]) else
  if p = «king-solomon» then decide ((words.drop 36).take 1 = ["שלמה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((paragraph8.drop 17).take 2 = ["א\"ר", "אליעזר"]) else
  if p = «isaiah» then decide ((paragraph8.drop 21).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rav-assi» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 13).take 6 = ["הסר", "ממך", "עקשות", "פה", "ולזות", "שפתים"]) ∧
    (advisable r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d s m : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «rav-assi» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 28).take 9 = ["לא", "קבלו", "גרים", "לא", "בימי", "דוד", "ולא", "בימי", "שלמה"]) ∧
    (accepted d s m = true ↔ d = false ∧ s = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> cases m <;> decide

end Talmud.NoConvertsInGoodTimes
