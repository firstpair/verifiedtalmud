import VerifiedTalmud.Catalog
/-! 72a:8–9. Three ribs, three places that Persia swallowed and disgorged in turn. Eating and drinking, corpulence, hair, and restlessness: one more than the ribs. -/
namespace Talmud.BearWithThreeRibs
open Catalog

def paragraph8 : List String := ["(דניאל", "ז,", "ה)", "ותלת", "עלעין", "בפומה", "בין", "שיניה", "אמר", "רבי", "יוחנן", "זו", "חלזון", "הדייב", "ונציבין", "שפעמים", "בולעתן", "ופעמים", "פולטתן"]
def paragraph9 : List String := ["(דניאל", "ז,", "ה)", "וארו", "חיוא", "אחרי", "תנינא", "דמיה", "לדוב", "תני", "רב", "יוסף", "אלו", "פרסיים", "שאוכלין", "ושותין", "כדוב", "ומסורבלין", "כדוב", "ומגדלין", "שער", "כדוב", "ואין", "להם", "מנוחה", "כדוב", "ר'", "אמי", "כי", "הוה", "חזי", "פרסא", "דרכיב", "אמר", "היינו", "דובא", "ניידא"]

def words : List String := paragraph8 ++ paragraph9
abbrev ribs : Nat := 3
abbrev places : List String := ["חלזון", "הדייב", "נציבין"]
abbrev bearTraits : List String := ["אוכלין ושותין", "מסורבלין", "מגדלין שער", "אין להם מנוחה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 28).take 3 = ["תני", "רב", "יוסף"]) else
  if p = «rabbi-ammi» then decide ((words.drop 45).take 2 = ["ר'", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 11).take 4 = ["זו", "חלזון", "הדייב", "ונציבין"]) ∧
    (places.length = ribs) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 41).take 4 = ["ואין", "להם", "מנוחה", "כדוב"]) ∧
    (bearTraits.length = ribs + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BearWithThreeRibs
