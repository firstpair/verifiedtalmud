import VerifiedTalmud.Catalog
/-! 37b:5–6. Index Thursday by zero. The same first Shabbat at offset two belongs to both candidate patterns. The daily reading covers every day and the weekly reading covers Shabbat alone. Preserve the unresolved choice. -/
namespace Talmud.TheFirstShabbatInTwoPatterns
open Catalog

def paragraph5 : List String := ["ה'", "בשבת", "וערב", "שבת", "ושבת", "שבת", "ושבת", "מהו", "הא", "שבת", "קמייתא", "בתר", "ה'", "בשבת", "וע\"ש", "שדינן", "ליה", "ואייעד", "לכולהו", "יומי", "או", "דילמא", "הא", "שבת", "קמייתא", "בתר", "שבתות", "הוא", "דשדינן", "ליה", "ולשבתות", "הוא", "דאייעד"]
def paragraph6 : List String := ["תיקו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev days := [0,1,2,9,16]
abbrev warned (daily sabbath : Bool) := daily || sabbath

theorem textualCase  :
    ((words.drop 0).take 8 = ["ה'", "בשבת", "וערב", "שבת", "ושבת", "שבת", "ושבת", "מהו"]) ∧
    (days.take 3 = [0,1,2] ∧ days.drop 2 = [2,2+7,2+7+7]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 17).take 3 = ["ואייעד", "לכולהו", "יומי"] ∧
     (words.drop 30).take 3 = ["ולשבתות", "הוא", "דאייעד"] ∧
     (words.drop 33).take 1 = ["תיקו:"]) ∧
    (warned true s ≠ warned false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheFirstShabbatInTwoPatterns
