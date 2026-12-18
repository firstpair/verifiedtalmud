import VerifiedTalmud.Catalog
/-! 148b:8–10. For a whole gift followed by a partial grant, assume the second grant stands. Model the two proposed reasons the first recipient loses the remainder. With a partial gift first, the second grant of the balance fails upon recovery. Assume both clauses concern the same outcome for the donor. Then loss in the reverse order makes the initial observation compatible with either retraction theory. -/
namespace Talmud.RecoveryAndTheOrderOfTwoGifts
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "חזרה", "במקצת", "הוי", "חזרה", "בכולה", "או", "לא", "תא", "שמע", "כולן", "לראשון", "ומקצתן", "לשני", "שני", "קנה", "ראשון", "לא", "קנה", "מאי", "לאו", "בשמת"]
def paragraph9 : List String := ["לא", "בשעמד"]
def paragraph10 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "מקצתן", "לראשון", "וכולן", "לשני", "ראשון", "קנה", "שני", "לא", "קנה", "אי", "אמרת", "בשלמא", "בשעמד", "משום", "הכי", "שני", "לא", "קנה", "אלא", "אי", "אמרת", "בשמת", "תרוייהו", "ליקנו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev remainder1948 (recovered totalRetraction : Bool) := !recovered && !totalRetraction

theorem textualCase (r : Bool) :
    ((words.drop 11).take 9 = ["כולן", "לראשון", "ומקצתן", "לשני", "שני", "קנה", "ראשון", "לא", "קנה"] ∧
     (words.drop 23).take 2 = ["לא", "בשעמד"]) ∧
    ((∀ t, remainder1948 r t = false → t = true) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 30).take 9 = ["מקצתן", "לראשון", "וכולן", "לשני", "ראשון", "קנה", "שני", "לא", "קנה"] ∧
     (words.drop 48).take 6 = ["אלא", "אי", "אמרת", "בשמת", "תרוייהו", "ליקנו"]) ∧
    ((¬ (r = false)) ↔ (∀ t, remainder1948 r t = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RecoveryAndTheOrderOfTwoGifts
