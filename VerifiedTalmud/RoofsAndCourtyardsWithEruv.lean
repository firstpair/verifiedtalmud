import VerifiedTalmud.Catalog
/-! 74a:3–5. A true flag marks that the residents made an eruv. Rav then forbids as a safeguard. Both permit whether or not an eruv was made. -/
namespace Talmud.RoofsAndCourtyardsWithEruv
open Catalog

def paragraph3 : List String := ["אמר", "רב", "הונא", "בר", "חיננא", "ואזדא", "רבי", "יוחנן", "לטעמיה", "דתנן", "(אמר", "ר\"ש)", "אחד", "גגות", "ואחד", "קרפיפות", "ואחד", "חצרות", "רשות", "אחת", "הן", "לכלים", "ששבתו", "לתוכן", "ולא", "לכלים", "ששבתו", "בתוך", "הבית"]
def paragraph4 : List String := ["ואמר", "רב", "הלכה", "כר\"ש", "והוא", "שלא", "עירבו", "אבל", "עירבו", "גזרינן", "דילמא", "אתי", "לאפוקי", "מאני", "דבתים", "לחצר"]
def paragraph5 : List String := ["ושמואל", "אמר", "בין", "עירבו", "ובין", "לא", "עירבו", "וכן", "א\"ר", "יוחנן", "הלכה", "כר\"ש", "בין", "עירבו", "ובין", "לא", "עירבו", "אלמא", "לא", "גזרינן", "דילמא", "אתי", "לאפוקי", "מאני", "דבתים", "לחצר", "הכא", "נמי", "לא", "גזרינן", "דילמא", "אתי", "לאפוקי", "מאני", "דחצר", "לחורבה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev permitted (p : Person) (eruv : Bool) : Bool := if p = «rav» then !eruv else true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 2).take 3 = ["הונא", "בר", "חיננא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["יוחנן", "לטעמיה"]) else
  if p = «rav» then decide ((words.drop 29).take 3 = ["ואמר", "רב", "הלכה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 1 = ["ושמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 3 = ["והוא", "שלא", "עירבו"]) ∧
    (permitted «rav» e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 47).take 5 = ["בין", "עירבו", "ובין", "לא", "עירבו"]) ∧
    (permitted «shmuel-(amora)» true = true ∧ permitted «rabbi-yochanan-b-napacha» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoofsAndCourtyardsWithEruv
