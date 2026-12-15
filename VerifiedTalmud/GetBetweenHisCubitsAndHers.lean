import VerifiedTalmud.Catalog
/-! 78b:1–2. The flags mark the bill reaching her four cubits and its still being in his. It takes effect once it leaves his four cubits for hers. Two sets of witnesses disagree, one saying the bill was nearer him and one nearer her, so her status is unresolved (none). Rabbah is Rabbah bar Naḥmani; Rav Yosef is Rav Yosef bar Ḥiyya. -/
namespace Talmud.GetBetweenHisCubitsAndHers
open Catalog

def paragraph1 : List String := ["וגט", "יוצא", "מארבע", "אמות", "שלו", "לד'", "אמות", "שלה"]
def paragraph2 : List String := ["והא", "אגיד", "גביה", "אלא", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "הכא", "בשתי", "כיתי", "עדים", "עסקינן", "אחת", "אומרת", "קרוב", "לו", "ואחת", "אומרת", "קרוב", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev divorced (inHerCubits inHisCubits : Bool) : Bool := inHerCubits && !inHisCubits
abbrev status (setA setB : Bool) : Option Bool := if setA == setB then some setA else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 8 = ["וגט", "יוצא", "מארבע", "אמות", "שלו", "לד'", "אמות", "שלה"]) ∧
    (divorced true false = true ∧ divorced false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 13 = ["הכא", "בשתי", "כיתי", "עדים", "עסקינן", "אחת", "אומרת", "קרוב", "לו", "ואחת", "אומרת", "קרוב", "לה"]) ∧
    (status true false = none ∧ status a a = some a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GetBetweenHisCubitsAndHers
