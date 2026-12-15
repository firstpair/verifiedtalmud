import VerifiedTalmud.Catalog
/-! 19a:6–7. Use the thresholds stated in this mishna and count completed days before the Festival. The pair records counting and interruption. False selects Shabbat and true a pilgrimage Festival. -/
namespace Talmud.TheThreeAndEightDayThresholds
open Catalog

def paragraph6 : List String := ["מתני׳", "הקובר", "את", "מתו", "שלשה", "ימים", "קודם", "לרגל", "בטלה", "הימנו", "גזרת", "שבעה", "שמונה", "בטלו", "הימנו", "גזרת", "שלשים"]
def paragraph7 : List String := ["מפני", "שאמרו", "שבת", "עולה", "ואינה", "מפסקת", "רגלים", "מפסיקין", "ואינן", "עולין"]

def words : List String := paragraph6 ++ paragraph7
abbrev seven61 (days : Nat) := 3 ≤ days
abbrev thirty61 (days : Nat) := 8 ≤ days
abbrev calendar61 (festival : Bool) := (!festival,festival)

theorem textualCase (d : Nat) :
    ((words.drop 4).take 13 = ["שלשה", "ימים", "קודם", "לרגל", "בטלה", "הימנו", "גזרת", "שבעה", "שמונה", "בטלו", "הימנו", "גזרת", "שלשים"]) ∧
    ((seven61 d ∧ ¬ thirty61 d) ↔ 3 ≤ d ∧ d ≤ 7) := by
  refine ⟨by decide, ?_⟩
  unfold seven61 thirty61
  omega

theorem consequence (f : Bool) :
    ((words.drop 19).take 8 = ["שבת", "עולה", "ואינה", "מפסקת", "רגלים", "מפסיקין", "ואינן", "עולין"]) ∧
    ((calendar61 f).1 ≠ (calendar61 f).2 ∧ (calendar61 f).2 = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheThreeAndEightDayThresholds
