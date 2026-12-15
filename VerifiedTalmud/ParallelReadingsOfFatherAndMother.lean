import VerifiedTalmud.Catalog
/-! 58a:10–11. The reading of father must share the nonmarital basis attributed to mother. Test this interpretation alone. Encode the two interpretive constraints jointly. They do not uniquely select a relative without the surrounding argument. -/
namespace Talmud.ParallelReadingsOfFatherAndMother
open Catalog

def paragraph10 : List String := ["אימא", "אשת", "אביו", "היינו", "באשתו", "ולא", "באשת", "חבירו", "אימא", "לאחר", "מיתה", "דומיא", "דאמו", "מה", "אמו", "דלאו", "אישות", "אף", "אביו", "דלאו", "אישות"]
def paragraph11 : List String := ["אמו", "אחות", "אמו", "ואימא", "אמו", "ממש", "היינו", "באשתו", "ולא", "באשת", "חברו", "ואימא", "לאחר", "מיתה", "דומיא", "דאביו", "מה", "אביו", "דלאו", "ממש", "אף", "אמו", "דלאו", "ממש"]

def words : List String := paragraph10 ++ paragraph11
abbrev parallelReading (marriage literal : Bool) := !marriage && !literal

theorem textualCase (l : Bool) :
    ((words.drop 11).take 10 = ["דומיא", "דאמו", "מה", "אמו", "דלאו", "אישות", "אף", "אביו", "דלאו", "אישות"]) ∧
    (parallelReading true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m l : Bool) :
    ((words.drop 21).take 3 = ["אמו", "אחות", "אמו"] ∧
     (words.drop 35).take 10 = ["דומיא", "דאביו", "מה", "אביו", "דלאו", "ממש", "אף", "אמו", "דלאו", "ממש"]) ∧
    (parallelReading m l = true ↔ m = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

end Talmud.ParallelReadingsOfFatherAndMother
