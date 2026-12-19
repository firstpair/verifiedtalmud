import VerifiedTalmud.Catalog
/-! 6a:1. The act cannot divorce another man’s wife. In this argument the context singles out the actor even when the formula lacks express identification. Compare accepting every abbreviated form with accepting only a clear one. Both accept the uniquely identified deed, but an ambiguous expression distinguishes the policies. -/
namespace Talmud.ClarityOfADivorceDeed
open Catalog

def words : List String := ["דאין", "אדם", "מגרש", "את", "אשת", "חבירו", "אבל", "בעלמא", "מי", "שמעת", "להו"]

def context5bp8 : List String := ["ורבא", "אמר", "אנא", "דאמרי", "אפי'", "לרבנן", "ע''כ", "לא", "קאמרי", "רבנן", "דלא", "בעינן", "ידים", "מוכיחות", "אלא", "גבי", "גט"]
def clear (explicitWords onlyReferent : Bool) := explicitWords || onlyReferent
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context5bp8.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["דאין", "אדם", "מגרש", "את", "אשת", "חבירו"]) ∧
    (((context5bp8.drop 10).take 7 = ["דלא", "בעינן", "ידים", "מוכיחות", "אלא", "גבי", "גט"]) ∧ (clear e true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["אבל", "בעלמא", "מי", "שמעת", "להו"]) ∧
    (((context5bp8.drop 10).take 7 = ["דלא", "בעינן", "ידים", "מוכיחות", "אלא", "גבי", "גט"]) ∧ (clear false true = true ∧ clear false false ≠ true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClarityOfADivorceDeed
