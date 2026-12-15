import VerifiedTalmud.Catalog
/-! 5a:6–8. For this comparison use four fingerbreadths per handbreadth. The two accounts of the inscription concern layout rather than width. The border belongs to the table. The frontplate is classified as an ornament, so its smaller width cannot determine the answer. -/
namespace Talmud.TheFrontplateAndTheSmallestVesselMeasure
open Catalog

def paragraph6 : List String := ["צא", "ולמד", "מפחות", "שבכלים", "שנאמר", "(שמות", "כה,", "כה)", "ועשית", "לו", "מסגרת", "טפח", "סביב", "מה", "להלן", "טפח", "אף", "כאן", "טפח", "ונילף", "מכלים", "גופייהו", "תפשת", "מרובה", "לא", "תפשת", "תפשת", "מועט", "תפשת"]
def paragraph7 : List String := ["ונילף", "מציץ", "דתניא", "ציץ", "דומה", "כמין", "טס", "של", "זהב", "ורחב", "ב'", "אצבעות", "ומוקף", "מאזן", "לאזן", "וכתוב", "עליו", "ב'", "שיטין", "יו\"ד", "ה\"א", "מלמעלה", "וקדש", "למ\"ד", "מלמטה", "וא\"ר", "אליעזר", "בר'", "יוסי", "אני", "ראיתיו", "ברומי", "וכתוב", "עליו", "קדש", "לה'", "בשיטה", "אחת"]
def paragraph8 : List String := ["דנין", "כלי", "מכלי", "ואין", "דנין", "כלי", "מתכשיט"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
inductive Example where | border | plate deriving DecidableEq
open Example
abbrev width : Example → Nat | border => 4 | plate => 2
abbrev eligible (e : Example) := e = border

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 54).take 4 = ["וא\"ר", "אליעזר", "בר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 10).take 3 = ["מסגרת", "טפח", "סביב"] ∧
     (words.drop 29).take 2 = ["ונילף", "מציץ"] ∧
     (words.drop 38).take 3 = ["ורחב", "ב'", "אצבעות"]) ∧
    (width plate < width border) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Example) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 67).take 7 = ["דנין", "כלי", "מכלי", "ואין", "דנין", "כלי", "מתכשיט"]) ∧
    (eligible e ↔ width e = 4) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheFrontplateAndTheSmallestVesselMeasure
