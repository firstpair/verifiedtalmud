import VerifiedTalmud.Catalog
/-! 50b:7–8. Compare the condition stated for the cup with the existence of another use. The latter matters to the distinction only before dilution. Switching availability of a second use changes the decision only when the question concerns ordinary usefulness and water has not been added. -/
namespace Talmud.YoseAndTheCupForBlessing
open Catalog

def paragraph7 : List String := ["א\"ר", "יוסי", "ברבי", "חנינא", "מודים", "חכמים", "לר\"א", "בכוס", "של", "ברכה", "שאין", "מברכין", "עליו", "עד", "שיתן", "לתוכו", "מים", "מ\"ט", "אמר", "רב", "אושעיא", "בעינן", "מצוה", "מן", "המובחר"]
def paragraph8 : List String := ["ורבנן", "למאי", "חזי", "א\"ר", "זירא", "חזי", "לקורייטי"]

def words : List String := paragraph7 ++ paragraph8
def appropriate (special diluted otherUse : Bool) := if special then diluted else (diluted || otherUse)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 19).take 2 = ["רב", "אושעיא"]) else
  if p = «rav-zera» then decide ((words.drop 29).take 1 = ["זירא"]) else
  false

theorem textualCase (d o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 7).take 3 = ["בכוס", "של", "ברכה"] ∧
     (words.drop 13).take 4 = ["עד", "שיתן", "לתוכו", "מים"] ∧
     (words.drop 30).take 2 = ["חזי", "לקורייטי"]) ∧
    (appropriate true d o ≠ appropriate false d o ↔ d = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 21).take 4 = ["בעינן", "מצוה", "מן", "המובחר"] ∧
     (words.drop 25).take 3 = ["ורבנן", "למאי", "חזי"]) ∧
    (appropriate s d true ≠ appropriate s d false ↔ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.YoseAndTheCupForBlessing
