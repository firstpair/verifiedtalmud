import VerifiedTalmud.Catalog
/-! 27a:10–11. Rank the Prophets and Writings together at zero, a single book at one and a full Torah at two. The upper item may not be lower in rank. Unavoidable overlap when rolling permits equal rank. Equality is precisely where weak placement order differs from strict increase. -/
namespace Talmud.StackingScrollsAndUnavoidableOverlap
open Catalog

def paragraph10 : List String := ["תא", "שמע", "מניחין", "ס\"ת", "על", "גבי", "תורה", "ותורה", "ע\"ג", "חומשין", "וחומשין", "ע\"ג", "נביאים", "וכתובים", "אבל", "לא", "נביאים", "וכתובים", "ע\"ג", "חומשין", "ולא", "חומשין", "על", "גבי", "תורה"]
def paragraph11 : List String := ["הנחה", "קאמרת", "שאני", "הנחה", "דלא", "אפשר", "דאי", "לא", "תימא", "הכי", "מיכרך", "היכי", "כרכינן", "והא", "קא", "יתיב", "דפא", "אחבריה", "אלא", "כיון", "דלא", "אפשר", "שרי", "הכא", "נמי", "כיון", "דלא", "אפשר", "שרי"]

def words : List String := paragraph10 ++ paragraph11
abbrev stack138 (top bottom : Nat) := bottom ≤ top

theorem textualCase  :
    ((words.drop 2).take 8 = ["מניחין", "ס\"ת", "על", "גבי", "תורה", "ותורה", "ע\"ג", "חומשין"] ∧
     (words.drop 14).take 11 = ["אבל", "לא", "נביאים", "וכתובים", "ע\"ג", "חומשין", "ולא", "חומשין", "על", "גבי", "תורה"]) ∧
    (stack138 2 2 ∧ stack138 2 1 ∧ stack138 1 0 ∧ ¬ stack138 0 1 ∧ ¬ stack138 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 35).take 3 = ["מיכרך", "היכי", "כרכינן"] ∧
     (words.drop 44).take 4 = ["כיון", "דלא", "אפשר", "שרי"]) ∧
    (stack138 a b ∧ ¬ b < a ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold stack138; omega

end Talmud.StackingScrollsAndUnavoidableOverlap
