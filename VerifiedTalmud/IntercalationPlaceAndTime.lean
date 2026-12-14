import VerifiedTalmud.Catalog
/-! 11b:8–9. The first flag marks the testimony of Ḥananya of Ono, who has no catalog entry. On the first view the place does not undo the act, and on his it does. The last flag marks an act done by day. The speaker of the supporting verse is read as Rabbi Abba. -/
namespace Talmud.IntercalationPlaceAndTime
open Catalog

def paragraph8 : List String := ["ת\"ר", "אין", "מעברין", "את", "השנים", "אלא", "ביהודה", "ואם", "עיברוה", "בגליל", "מעוברת", "העיד", "חנניה", "איש", "אונו", "אם", "עיברוה", "בגליל", "אינה", "מעוברת", "א\"ר", "יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי", "מאי", "טעמא", "דחנניה", "איש", "אונו", "אמר", "קרא", "(דברים", "יב,", "ה)", "לשכנו", "תדרשו", "ובאת", "שמה", "כל", "דרישה", "שאתה", "דורש", "לא", "יהיו", "אלא", "בשכנו", "של", "מקום"]
def paragraph9 : List String := ["ת\"ר", "אין", "מעברין", "את", "השנה", "אלא", "ביום", "ואם", "עיברוה", "בלילה", "אינה", "מעוברת", "ואין", "מקדשין", "את", "החדש", "אלא", "ביום", "ואם", "קידשוהו", "בלילה", "אינו", "מקודש", "א\"ר", "אבא", "מאי", "קרא", "(תהלים", "פא,", "ד)", "תקעו", "בחדש", "שופר", "בכסה", "ליום", "חגנו", "איזהו", "חג", "שהחדש", "מתכסה", "בו", "הוי", "אומר", "זה", "ראש", "השנה", "וכתיב", "כי", "חוק", "לישראל", "הוא", "משפט", "לאלהי", "יעקב", "מה", "משפט", "ביום", "אף", "קידוש", "החדש", "ביום"]

def words : List String := paragraph8 ++ paragraph9
abbrev stands (strictAboutPlace inJudea byDay : Bool) := (inJudea || !strictAboutPlace) && byDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 21).take 6 = ["יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-abba» then decide ((words.drop 75).take 1 = ["אבא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 7).take 4 = ["ואם", "עיברוה", "בגליל", "מעוברת"]) ∧
    (stands false j true = true ∧ (stands true j true = true ↔ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (s j : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 58).take 5 = ["ואם", "עיברוה", "בלילה", "אינה", "מעוברת"]) ∧
    (stands s j false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.IntercalationPlaceAndTime
