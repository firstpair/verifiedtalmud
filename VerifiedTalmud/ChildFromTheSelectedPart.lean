import VerifiedTalmud.Catalog
/-! 31a:18–19. The first flag says the matter is the selected part, the second that it is the whole drop. A person is formed only from the selected part. David says: You winnowed me; the child comes from what was winnowed, not from all of it. -/
namespace Talmud.ChildFromTheSelectedPart
open Catalog

def paragraph18 : List String := ["דריש", "רבי", "חנינא", "בר", "פפא", "מאי", "דכתיב", "(תהלים", "קלט,", "ג)", "ארחי", "ורבעי", "זרית", "וכל", "דרכי", "הסכנת", "מלמד", "שלא", "נוצר", "אדם", "מן", "כל", "הטפה", "אלא", "מן", "הברור", "שבה", "תנא", "דבי", "רבי", "ישמעאל", "משל", "לאדם", "שזורה", "בבית", "הגרנות", "נוטל", "את", "האוכל", "ומניח", "את", "הפסולת"]
def paragraph19 : List String := ["כדרבי", "אבהו", "דרבי", "אבהו", "רמי", "כתיב", "(שמואל", "ב", "כב,", "מ)", "ותזרני", "חיל", "וכתיב", "(תהלים", "יח,", "לג)", "האל", "המאזרני", "חיל", "אמר", "דוד", "לפני", "הקב\"ה", "רבש\"ע", "זיריתני", "וזרזתני"]

def words : List String := paragraph18 ++ paragraph19
abbrev formsChild (selectedPart wholeDrop : Bool) : Bool := selectedPart && !wholeDrop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 2).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 43).take 1 = ["אבהו"]) else
  if p = «king-david» then decide ((words.drop 62).take 1 = ["דוד"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 16).take 11 = ["מלמד", "שלא", "נוצר", "אדם", "מן", "כל", "הטפה", "אלא", "מן", "הברור", "שבה"]) ∧
    (formsChild true false = true ∧ formsChild false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 66).take 2 = ["זיריתני", "וזרזתני"]) ∧
    (formsChild a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ChildFromTheSelectedPart
