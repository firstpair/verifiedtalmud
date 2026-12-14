import VerifiedTalmud.Catalog
/-! 23a:6–7. The flags mark that the eater intended a forbidden food and that what he ate was forbidden. If one who meant to eat lamb and ate pork bears iniquity, one who meant pork and ate pork does all the more. The flags mark Isi ben Yehuda’s reading and a case of two pieces, one forbidden and one permitted. The first tanna reads the verse of a single doubtful piece; Isi of two pieces. -/
namespace Talmud.IsiAndTheTwoPieces
open Catalog

def paragraph6 : List String := ["ומה", "מי", "שנתכוון", "לעלות", "בידו", "בשר", "טלה", "ועלה", "בידו", "בשר", "חזיר", "כגון", "חתיכה", "ספק", "של", "שומן", "ספק", "של", "חלב", "אמר", "קרא", "ונשא", "עונו", "מי", "שנתכוון", "לעלות", "בידו", "בשר", "חזיר", "ועלה", "בידו", "בשר", "חזיר", "עאכ\"ו"]
def paragraph7 : List String := ["איסי", "בן", "יהודה", "אומר", "ולא", "ידע", "ואשם", "ונשא", "עונו", "ומה", "מי", "שנתכוון", "לעלות", "בידו", "בשר", "טלה", "ועלה", "בידו", "בשר", "חזיר", "כגון", "שתי", "חתיכות", "אחת", "של", "חלב", "ואחת", "של", "שומן", "ונשא", "עונו", "המתכוון", "לעלות", "בידו", "בשר", "חזיר", "ועלה", "בידו", "בשר", "חזיר", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph6 ++ paragraph7
abbrev needsAtonement (intendedSin ateForbidden : Bool) : Bool := intendedSin || ateForbidden
abbrev verseCase (isiReading twoPieces : Bool) : Bool := isiReading == twoPieces

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((words.drop 34).take 4 = ["איסי", "בן", "יהודה", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 19).take 4 = ["אמר", "קרא", "ונשא", "עונו"]) ∧
    (needsAtonement false true = true ∧ needsAtonement true a = true ∧ needsAtonement false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i t : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 54).take 9 = ["כגון", "שתי", "חתיכות", "אחת", "של", "חלב", "ואחת", "של", "שומן"]) ∧
    (verseCase true true = true ∧ verseCase false true = false ∧ (verseCase i t = true → i = t)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.IsiAndTheTwoPieces
