import VerifiedTalmud.Catalog
/-! 27a:5–6. Compare requiring an increase in sanctity with allowing an exception if no higher level exists. The question remains open. Give both models the same result for a completed sale. For a proposed lateral exchange at the highest level, let only the permissive model allow it. -/
namespace Talmud.ScrollExchangeQuestion
open Catalog

def paragraph5 : List String := ["אבל", "מכרו", "תורה", "לא", "יקחו", "ספרים", "וכו':", "איבעיא", "להו", "מהו", "למכור", "ס\"ת", "ישן", "ליקח", "בו", "חדש", "כיון", "דלא", "מעלי", "ליה", "אסור", "או", "דלמא", "כיון", "דליכא", "לעלויי", "עילוייא", "אחרינא", "שפיר", "דמי"]
def paragraph6 : List String := ["תא", "שמע", "אבל", "מכרו", "תורה", "לא", "יקחו", "ספרים", "ספרים", "הוא", "דלא", "הא", "תורה", "בתורה", "שפיר", "דמי", "מתני'", "דיעבד", "כי", "קא", "מיבעיא", "לן", "לכתחלה"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted (rise higherPossible : Bool) := rise || !higherPossible

theorem textualCase (r h : Bool) :
    ((words.drop 16).take 5 = ["כיון", "דלא", "מעלי", "ליה", "אסור"] ∧
     (words.drop 23).take 7 = ["כיון", "דליכא", "לעלויי", "עילוייא", "אחרינא", "שפיר", "דמי"]) ∧
    (permitted r h ≠ r ↔ r = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

theorem consequence (done : Bool) :
    ((words.drop 46).take 7 = ["מתני'", "דיעבד", "כי", "קא", "מיבעיא", "לן", "לכתחלה"]) ∧
    ((if done then true else false) ≠ (if done then true else permitted false false) ↔ done = false) := by
  refine ⟨by decide, ?_⟩
  cases done <;> decide

end Talmud.ScrollExchangeQuestion
