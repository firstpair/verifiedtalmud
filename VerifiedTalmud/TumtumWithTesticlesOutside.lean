import VerifiedTalmud.Catalog
/-! 4a:6–7. The first flag marks a male side, the second a hermaphrodite. Though he has a male side, a hermaphrodite is a category of his own and is exempt from appearing. A verse is not needed to exclude a mere uncertainty; Abaye explains that the verse speaks of a tumtum whose testicles are outside. -/
namespace Talmud.TumtumWithTesticlesOutside
open Catalog

def paragraph6 : List String := ["אמר", "מר", "זכורך", "להוציא", "טומטום", "ואנדרוגינוס", "בשלמא", "אנדרוגינוס", "אצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ואית", "ליה", "צד", "זכרות", "ליחייב", "קמ\"ל", "דבריה", "בפני", "עצמו", "הוא"]
def paragraph7 : List String := ["אלא", "טומטום", "ספיקא", "הוא", "מי", "אצטריך", "קרא", "למעוטי", "ספיקא", "אמר", "אביי", "כשביציו", "מבחוץ"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustAppear (maleSide hermaphrodite : Bool) := maleSide && !hermaphrodite
abbrev verseNeeded (uncertain testiclesOutside : Bool) := !uncertain || testiclesOutside

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 32).take 3 = ["אמר", "אביי", "כשביציו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 4 = ["דבריה", "בפני", "עצמו", "הוא"]) ∧
    (mustAppear m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 2 = ["כשביציו", "מבחוץ"]) ∧
    (verseNeeded true false = false ∧ verseNeeded true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TumtumWithTesticlesOutside
