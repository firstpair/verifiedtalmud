import VerifiedTalmud.Catalog
/-! 10b:4–5. The inquiry runs from Yoḥanan ben Bag Bag to Yehuda ben Beteira in Netzivin. The correspondence with ben Bag Bag supplies the context for using the earlier Beteira entry. Assume an otherwise eligible marriage to a priest. The reply distinguishes the inference about betrothal from actual permission pending entry into the wedding canopy. -/
namespace Talmud.TheLetterToNetzivin
open Catalog

def paragraph4 : List String := ["תא", "שמע", "וכבר", "שלח", "יוחנן", "בן", "בג", "בג", "אצל", "רבי", "יהודה", "בן", "בתירה", "לנציבין", "שמעתי", "עליך", "שאתה", "אומר", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "שלח", "לו", "ואתה", "אי", "אתה", "אומר", "כן", "מוחזקני", "בך", "שאתה", "בקי", "בחדרי", "תורה", "לדרוש", "בקל", "וחומר", "אי", "אתה", "יודע"]
def paragraph5 : List String := ["ומה", "שפחה", "כנענית", "שאין", "ביאתה", "מאכילתה", "בתרומה", "כספה", "מאכילתה", "בתרומה", "זו", "שביאתה", "מאכילתה", "בתרומה", "אינו", "דין", "שכספה", "מאכילתה", "בתרומה", "אבל", "מה", "אעשה", "שהרי", "אמרו", "חכמים", "אין", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "עד", "שתכנס", "לחופה"]

def words : List String := paragraph4 ++ paragraph5
abbrev letter := («yochanan-ben-bag-bag»,«rabbi-yehudah-b-betera-(i)»)
abbrev permitted (betrothed entered : Bool) := betrothed && entered

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 4).take 4 = ["יוחנן", "בן", "בג", "בג"]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 9).take 4 = ["רבי", "יהודה", "בן", "בתירה"]) else
  false

theorem textualCase  :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 3).take 11 = ["שלח", "יוחנן", "בן", "בג", "בג", "אצל", "רבי", "יהודה", "בן", "בתירה", "לנציבין"] ∧
     (words.drop 23).take 7 = ["שלח", "לו", "ואתה", "אי", "אתה", "אומר", "כן"]) ∧
    (letter.swap = («rabbi-yehudah-b-betera-(i)»,«yochanan-ben-bag-bag») ∧ letter.swap ≠ letter) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 56).take 5 = ["אינו", "דין", "שכספה", "מאכילתה", "בתרומה"] ∧
     (words.drop 67).take 9 = ["אין", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "עד", "שתכנס", "לחופה"]) ∧
    (permitted true e = e ∧ permitted true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheLetterToNetzivin
