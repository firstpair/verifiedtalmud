import VerifiedTalmud.Catalog
/-! 110b:11–14. For the same seven hundred zuz, start the lease with a cycle and allow one Sabbatical year in the observed interval. The cycle counts it, the seven cultivation years exclude it. List the night and day windows in that order as in the mishna. A full shift earns its wage at the end, so the collection period begins in the following period. Use the stated windows for hourly and longer hires. -/
namespace Talmud.SabbaticalYearAndWorkersDeadlines
open Catalog

def paragraph11 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "לשבוע", "אחד", "בשבע", "מאות", "זוז", "השביעית", "מן", "המנין", "קבלה", "הימנו", "שבע", "שנים", "בשבע", "מאות", "זוז", "אין", "השביעית", "מן", "המנין"]
def paragraph12 : List String := ["שכיר", "יום", "גובה", "כל", "הלילה", "שכיר", "לילה", "גובה", "כל", "היום", "שכיר", "שעות", "גובה", "כל", "הלילה", "וכל", "היום", "שכיר", "שבת", "שכיר", "חדש", "שכיר", "שנה", "שכיר", "שבוע", "יצא", "ביום", "גובה", "כל", "היום", "יצא", "בלילה", "גובה", "כל", "הלילה", "וכל", "היום:"]
def paragraph13 : List String := ["גמ׳", "ת\"ר", "מנין", "לשכיר", "יום", "שגובה", "כל", "הלילה", "ת\"ל", "(ויקרא", "יט,", "יג)", "לא", "תלין", "פעולת", "שכיר", "אתך", "עד", "בקר", "ומנין", "לשכיר", "לילה", "שגובה", "כל", "היום", "שנאמר", "(דברים", "כד,", "טו)", "ביומו", "תתן", "שכרו"]
def paragraph14 : List String := ["ואימא", "איפכא", "שכירות", "אינה", "משתלמת", "אלא", "בסוף"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def yearsCredited (cycle : Bool) (elapsed : Nat) :=
  if cycle || elapsed < 7 then elapsed else elapsed - 1
inductive Term where
  | day | night | hours | longDay | longNight
  deriving DecidableEq
def windows : Term → Bool × Bool
  | .day => (true, false)
  | .night | .longDay => (false, true)
  | .hours | .longNight => (true, true)

theorem textualCase (elapsed : Nat) :
    ((words.drop 4).take 8 = ["לשבוע", "אחד", "בשבע", "מאות", "זוז", "השביעית", "מן", "המנין"] ∧
     (words.drop 14).take 9 = ["שבע", "שנים", "בשבע", "מאות", "זוז", "אין", "השביעית", "מן", "המנין"]) ∧
    (elapsed ≤ 8 → ((7 ≤ yearsCredited true elapsed ↔ 7 ≤ elapsed) ∧ (7 ≤ yearsCredited false elapsed ↔ elapsed = 8))) := by
  refine ⟨by decide, ?_⟩
  by_cases h : elapsed < 7 <;> simp [yearsCredited, h] <;> omega

theorem consequence (t : Term) :
    ((words.drop 23).take 10 = ["שכיר", "יום", "גובה", "כל", "הלילה", "שכיר", "לילה", "גובה", "כל", "היום"] ∧
     (words.drop 33).take 7 = ["שכיר", "שעות", "גובה", "כל", "הלילה", "וכל", "היום"] ∧
     (words.drop 48).take 12 = ["יצא", "ביום", "גובה", "כל", "היום", "יצא", "בלילה", "גובה", "כל", "הלילה", "וכל", "היום:"] ∧
     (words.drop 72).take 7 = ["לא", "תלין", "פעולת", "שכיר", "אתך", "עד", "בקר"] ∧
     (words.drop 89).take 3 = ["ביומו", "תתן", "שכרו"] ∧
     (words.drop 94).take 5 = ["שכירות", "אינה", "משתלמת", "אלא", "בסוף"]) ∧
    ((windows t = (true, true) ↔ t = .hours ∨ t = .longNight) ∧ windows .day = (true, false) ∧ windows .night = windows .longDay) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SabbaticalYearAndWorkersDeadlines
