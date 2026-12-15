import VerifiedTalmud.Catalog
/-! 30b:19. Fix presence at the later time. Compare the two proposed readings before the resolution. Test the prior presence requirement alone, without deciding any other condition for exile. -/
namespace Talmud.TwoTemporalReadingsOfFinds
open Catalog

def words : List String := ["למימרא", "דמצא", "השתא", "משמע", "ורמינהו", "{דברים", "יט", "}", "ומצא", "פרט", "לממציא", "עצמו", "מיכן", "אמר", "רבי", "אליעזר", "אם", "משיצאה", "אבן", "מתחת", "ידו", "הוציא", "הלה", "את", "ראשו", "וקיבלה", "פטור", "אלמא", "מצא", "מידי", "דאיתיה", "מעיקרא", "משמע"]

abbrev fits (newReading presentEarlier : Bool) := newReading != presentEarlier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["למימרא", "דמצא", "השתא", "משמע"] ∧
     (words.drop 8).take 4 = ["ומצא", "פרט", "לממציא", "עצמו"]) ∧
    (fits true p ≠ fits false p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 4 = ["מיכן", "אמר", "רבי", "אליעזר"] ∧
     (words.drop 26).take 7 = ["פטור", "אלמא", "מצא", "מידי", "דאיתיה", "מעיקרא", "משמע"]) ∧
    (fits false p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoTemporalReadingsOfFinds
