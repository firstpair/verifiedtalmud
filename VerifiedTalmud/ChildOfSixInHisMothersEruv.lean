import VerifiedTalmud.Catalog
/-! 82a:15–16. Rav Assi rules a child of six is included; the baraita includes any child who still needs his mother. Rav Assi is left unnamed since the catalog splits him into two entries. The flag marks a child who still needs his mother; only a child who does not need her is obligated. -/
namespace Talmud.ChildOfSixInHisMothersEruv
open Catalog

def paragraph15 : List String := ["אמר", "רב", "אסי", "קטן", "בן", "שש", "יוצא", "בעירוב", "אמו", "מיתיבי", "קטן", "שצריך", "לאמו", "יוצא", "בעירוב", "אמו", "ושאין", "צריך", "לאמו", "אין", "יוצא", "בעירוב", "אמו"]
def paragraph16 : List String := ["ותנן", "נמי", "גבי", "סוכה", "כי", "האי", "גוונא", "קטן", "שאין", "צריך", "לאמו", "חייב", "בסוכה"]

def words : List String := paragraph15 ++ paragraph16
abbrev included (age : Nat) (needsMother : Bool) : Bool := decide (age ≤ 6) || needsMother
abbrev sukkaObligated (needsMother : Bool) : Bool := !needsMother

theorem textualCase  :
    ((words.drop 3).take 6 = ["קטן", "בן", "שש", "יוצא", "בעירוב", "אמו"]) ∧
    (included 6 false = true ∧ included 7 false = false ∧ included 7 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 30).take 6 = ["קטן", "שאין", "צריך", "לאמו", "חייב", "בסוכה"]) ∧
    (sukkaObligated n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ChildOfSixInHisMothersEruv
