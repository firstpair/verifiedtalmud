import VerifiedTalmud.Catalog
/-! 21b:1–2. A true flag marks the obligation taught by ben Azzai; a false one, Rabbi Eliezer’s opposition, which the Gemara softens to “as if” he taught her frivolity. The second flag records cunning that was there before any learning. -/
namespace Talmud.WisdomBringsCunning
open Catalog

def paragraph1 : List String := ["אומר", "בן", "עזאי", "חייב", "אדם", "ללמד", "את", "וכו'", "ר'", "אליעזר", "אומר", "כל", "המלמד", "את", "בתו", "תורה", "מלמדה", "תיפלות", "תיפלות", "ס\"ד", "אלא", "אימא", "כאילו", "למדה", "תיפלות"]
def paragraph2 : List String := ["א\"ר", "אבהו", "מ\"ט", "דר\"א", "דכתיב", "(משלי", "ח,", "יב)", "אני", "חכמה", "שכנתי", "ערמה", "כיון", "שנכנסה", "חכמה", "באדם", "נכנסה", "עמו", "ערמומית"]

def words : List String := paragraph1 ++ paragraph2
def viewOn (obliged : Bool) : Person := if obliged then «shimon-b-azzai» else «rabbi-eliezer-b-hyrcanus»
abbrev cunningPresent (wisdomEntered cunningBefore : Bool) := wisdomEntered || cunningBefore

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 1).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["אליעזר", "אומר"]) else
  if p = «rabbi-abahu» then decide ((words.drop 26).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 3).take 4 = ["חייב", "אדם", "ללמד", "את"]) ∧
    (viewOn true = «shimon-b-azzai» ∧ viewOn false = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 37).take 7 = ["כיון", "שנכנסה", "חכמה", "באדם", "נכנסה", "עמו", "ערמומית"]) ∧
    (cunningPresent true c = true ∧ (cunningPresent false c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WisdomBringsCunning
