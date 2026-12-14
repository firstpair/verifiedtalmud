import VerifiedTalmud.Catalog
/-! 49b:3–5. The first flag marks the first baraita and the second a baraita phrased with “just as”. The second baraita is precise, so the first is the one reversed. The first flag marks Rabbi Yishmael reporting the lenient ruling in his fathers’ name and the second his holding it himself. Reporting it does not make it his view. -/
namespace Talmud.ReverseTheFirstBaraita
open Catalog

def paragraph3 : List String := ["שלח", "רבין", "משמיה", "דר'", "יוחנן", "כך", "היא", "הצעה", "של", "משנה", "ואיפוך", "קמייתא"]
def paragraph4 : List String := ["מאי", "חזית", "דאפכת", "קמייתא", "איפוך", "בתרייתא", "שאני", "הכא", "כיון", "דקתני", "מה", "דווקא"]
def paragraph5 : List String := ["אי", "הכי", "כר'", "ישמעאל", "כר'", "עקיבא", "היא", "אמר", "רב", "נחמן", "בר", "יצחק", "שאמר", "משום", "אבותיו", "וליה", "לא", "ס\"ל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev reverseThis (isFirst usesJustAs : Bool) := isFirst && !usesJustAs
abbrev ownView (reportsFathers holdsIt : Bool) := holdsIt

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 0).take 2 = ["שלח", "רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 2 = ["כר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 28).take 2 = ["כר'", "עקיבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 31).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 7 = ["כך", "היא", "הצעה", "של", "משנה", "ואיפוך", "קמייתא"]) ∧
    (reverseThis true false = true ∧ reverseThis b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r h : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 36).take 3 = ["שאמר", "משום", "אבותיו"]) ∧
    (ownView true false = false ∧ ownView r h = h) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.ReverseTheFirstBaraita
