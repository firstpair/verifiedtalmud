import VerifiedTalmud.Catalog
/-! 54b:7–8. For exact repetitions of the stated nine-and-nine pattern, the recorded eight days per cycle amount to four ninths of the complete interval. The complement within each complete eighteen-day cycle exceeds the recorded count by two. Across any positive number of cycles this cannot give two equal halves. -/
namespace Talmud.NineDayAlternation
open Catalog

def paragraph7 : List String := ["תשעה", "ימים", "טמאין", "ותשעה", "ימים", "טהורין", "משמשת", "שמונה", "ימים", "מתוך", "שמונה", "עשר"]
def paragraph8 : List String := ["עשרה", "ימים", "טמאין", "ועשרה", "ימים", "טהורים", "ימי", "שמושה", "כימי", "זיבתה", "וכן", "למאה", "וכן", "לאלף"]

def words : List String := paragraph7 ++ paragraph8
def recordedDays (cycles : Nat) := 8 * cycles

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["תשעה", "ימים", "טמאין", "ותשעה", "ימים", "טהורין"] ∧
     (words.drop 7).take 5 = ["שמונה", "ימים", "מתוך", "שמונה", "עשר"]) ∧
    (9 * recordedDays n = 4 * (18*n)) := by
  refine ⟨by decide, ?_⟩
  unfold recordedDays
  omega

theorem consequence (n : Nat) :
    ((words.drop 7).take 5 = ["שמונה", "ימים", "מתוך", "שמונה", "עשר"] ∧
     (words.drop 12).take 6 = ["עשרה", "ימים", "טמאין", "ועשרה", "ימים", "טהורים"]) ∧
    (18*n - recordedDays n = recordedDays n + 2*n ∧ (18*n = 2*recordedDays n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold recordedDays
  omega

end Talmud.NineDayAlternation
