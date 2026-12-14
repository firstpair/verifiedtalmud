import VerifiedTalmud.Catalog
/-! 58a:18–19. Ten are needed for the animal tithe. The flag records that both were born in the same year. A threshing season within the year does not divide them. -/
namespace Talmud.FiveBeforeFiveAfter
open Catalog

def paragraph18 : List String := ["פשיטא", "מהו", "דתימא", "כי", "היכי", "דמפסקי", "שנים", "מפסקי", "גרנות", "קמ\"ל"]
def paragraph19 : List String := ["כדתנן", "חמשה", "לפני", "ראש", "השנה", "וחמשה", "לאחר", "ראש", "השנה", "אין", "מצטרפין", "חמשה", "לפני", "הגורן", "וחמשה", "לאחר", "הגורן", "הרי", "אלו", "מצטרפין"]

def words : List String := paragraph18 ++ paragraph19
abbrev joins (sameYear : Bool) := sameYear

theorem textualCase (a b : Nat) :
    ((words.drop 21).take 9 = ["חמשה", "לפני", "הגורן", "וחמשה", "לאחר", "הגורן", "הרי", "אלו", "מצטרפין"]) ∧
    (a = 5 → b = 5 → a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Bool) :
    ((words.drop 11).take 10 = ["חמשה", "לפני", "ראש", "השנה", "וחמשה", "לאחר", "ראש", "השנה", "אין", "מצטרפין"]) ∧
    (joins y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FiveBeforeFiveAfter
