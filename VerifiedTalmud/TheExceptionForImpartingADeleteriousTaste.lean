import VerifiedTalmud.Catalog
/-! 37b:1–3. Assume transmission of forbidden flavor. For a non-detrimental taste compare the proposed general rule and the vessel case. Use the exceptional treatment of the vessels as asserted at this stage of the discussion. -/
namespace Talmud.TheExceptionForImpartingADeleteriousTaste
open Catalog

def paragraph1 : List String := ["יליף", "מגיעולי", "עובדי", "כוכבים", "דאמר", "רחמנא", "(במדבר", "לא,", "כג)", "כל", "דבר", "אשר", "יבא", "באש", "למימרא", "דאסירי", "גיעולי", "עובדי", "כוכבים", "לאו", "טעמא", "בעלמא", "הוא", "ואסור", "הכא", "נמי", "לא", "שנא"]
def paragraph2 : List String := ["ולרבנן", "נמי", "תיפוק", "להו", "מגיעולי", "עובדי", "כוכבים", "אמר", "ליה", "התם", "חידוש", "הוא", "דהא", "בכל", "התורה", "כולה", "נותן", "טעם", "לפגם", "מותר"]
def paragraph3 : List String := ["וגבי", "גיעולי", "עובדי", "כוכבים", "אסור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forbidden (vessel detrimental : Bool) := vessel || !detrimental

theorem textualCase  :
    ((words.drop 19).take 9 = ["לאו", "טעמא", "בעלמא", "הוא", "ואסור", "הכא", "נמי", "לא", "שנא"]) ∧
    (forbidden true false = true ∧ forbidden false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 37).take 3 = ["התם", "חידוש", "הוא"] ∧
     (words.drop 44).take 4 = ["נותן", "טעם", "לפגם", "מותר"] ∧
     (words.drop 48).take 5 = ["וגבי", "גיעולי", "עובדי", "כוכבים", "אסור"]) ∧
    (forbidden true d ≠ forbidden false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheExceptionForImpartingADeleteriousTaste
