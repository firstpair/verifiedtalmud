import VerifiedTalmud.Catalog
/-! 3a:13–14. The courtyard is too small for either to compel division. The first flag is an acquisition of named sides of the courtyard; the second is Rav Ashi’s case, that each walked into his part and took possession. -/
namespace Talmud.AgreementToDivide
open Catalog

def paragraph13 : List String := ["במאי", "אוקימתא", "למתני'", "בשאין", "בה", "דין", "חלוקה", "אי", "בשאין", "בה", "דין", "חלוקה", "כי", "רצו", "מאי", "הוי", "נהדרו", "בהו", "א\"ר", "אסי", "א\"ר", "יוחנן", "שקנו", "מידן"]
def paragraph14 : List String := ["וכי", "קנו", "מידן", "מאי", "הוי", "קנין", "דברים", "בעלמא", "הוא", "בשקנו", "מידן", "ברוחות", "רב", "אשי", "אמר", "כגון", "שהלך", "זה", "בתוך", "שלו", "והחזיק", "וזה", "בתוך", "שלו", "והחזיק:"]

def words : List String := paragraph13 ++ paragraph14
abbrev bound (agreed actOfAcquisition : Bool) := agreed && actOfAcquisition
abbrev effective (specifiedSides tookPossession : Bool) := specifiedSides || tookPossession

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 19).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["יוחנן", "שקנו"]) else
  if p = «rav-ashi» then decide ((words.drop 36).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["כי", "רצו", "מאי", "הוי", "נהדרו", "בהו"]) ∧
    (bound true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["קנין", "דברים", "בעלמא", "הוא"]) ∧
    (effective false false = false ∧ effective true p = true ∧ effective s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.AgreementToDivide
