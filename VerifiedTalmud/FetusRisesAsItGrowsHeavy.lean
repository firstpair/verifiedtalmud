import VerifiedTalmud.Catalog
/-! 31a:11–12. The first flag marks a container whose mouth faces up, the second the Holy One’s work. A person’s upright flask may or may not keep its contents; the womb opens downward and keeps the fetus. On a person’s scale a heavier load sinks; the heavier the fetus grows, the higher it rises. Rav Ḥinnana bar Pappa is taken to be the catalog’s Babylonian Rabbi Ḥanina bar Pappa. -/
namespace Talmud.FetusRisesAsItGrowsHeavy
open Catalog

def paragraph11 : List String := ["דרש", "רב", "חיננא", "בר", "פפא", "מאי", "דכתיב", "(איוב", "ט,", "י)", "עושה", "גדולות", "עד", "אין", "חקר", "ונפלאות", "עד", "אין", "מספר", "בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "נותן", "חפץ", "בחמת", "צרורה", "ופיה", "למעלה", "ספק", "משתמר", "ספק", "אין", "משתמר", "ואילו", "הקב\"ה", "צר", "העובר", "במעי", "אשה", "פתוחה", "ופיה", "למטה", "ומשתמר"]
def paragraph12 : List String := ["דבר", "אחר", "אדם", "נותן", "חפציו", "לכף", "מאזנים", "כל", "זמן", "שמכביד", "יורד", "למטה", "ואילו", "הקב\"ה", "כל", "זמן", "שמכביד", "הולד", "עולה", "למעלה"]

def words : List String := paragraph11 ++ paragraph12
abbrev doubtfulKeeping (openingUp byGod : Bool) : Bool := openingUp && !byGod
abbrev rises (heavier byGod : Bool) : Bool := heavier && byGod

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 2).take 3 = ["חיננא", "בר", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 36).take 5 = ["ספק", "משתמר", "ספק", "אין", "משתמר"]) ∧
    (doubtfulKeeping true false = true ∧ doubtfulKeeping false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 65).take 6 = ["כל", "זמן", "שמכביד", "הולד", "עולה", "למעלה"]) ∧
    (rises true true = true ∧ rises true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusRisesAsItGrowsHeavy
