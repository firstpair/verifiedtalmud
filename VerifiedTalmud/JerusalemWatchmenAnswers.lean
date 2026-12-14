import VerifiedTalmud.Catalog
/-! 87a:18–19. Check the order of the two quotations given in answer to the question about the watchmen’s words. The answer about the earlier period follows both answers to the initial question. The comparison is of textual position, not historical dating. -/
namespace Talmud.JerusalemWatchmenAnswers
open Catalog

def paragraph18 : List String := ["כתיב", "(ישעיהו", "סב,", "ו)", "על", "חומותיך", "ירושלים", "הפקדתי", "שומרים", "כל", "היום", "וכל", "הלילה", "תמיד", "לא", "יחשו", "המזכירים", "את", "ה'", "אל", "דמי", "לכם", "מאי", "אמרי", "הכי", "אמר", "רבא", "בר", "רב", "שילא", "(תהלים", "קב,", "יד)", "אתה", "תקום", "תרחם", "ציון"]
def paragraph19 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "(תהלים", "קמז,", "ב)", "בונה", "ירושלים", "ה'", "ומעיקרא", "מאי", "הוו", "אמרי", "אמר", "רבא", "בר", "רב", "שילא", "(תהלים", "קלב,", "יג)", "כי", "בחר", "ה'", "בציון", "אוה", "למושב", "לו:"]

def words : List String := paragraph18 ++ paragraph19
def mercy : Nat := 33
def rebuilding : Nat := 45
def earlier : Nat := 60

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 40).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 2 = ["מאי", "אמרי"] ∧
     (words.drop 33).take 4 = ["אתה", "תקום", "תרחם", "ציון"] ∧
     (words.drop 37).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"] ∧
     (words.drop 45).take 2 = ["בונה", "ירושלים"]) ∧
    (mercy < rebuilding) := by
  refine ⟨by decide, ?_⟩
  unfold mercy rebuilding
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 48).take 4 = ["ומעיקרא", "מאי", "הוו", "אמרי"] ∧
     (words.drop 60).take 2 = ["כי", "בחר"]) ∧
    (mercy < earlier ∧ rebuilding < earlier) := by
  refine ⟨by decide, ?_⟩
  unfold mercy rebuilding earlier
  decide

end Talmud.JerusalemWatchmenAnswers
