import VerifiedTalmud.Catalog
/-! 114a:11–12. Use the passage’s contrast between actual despair and an unspecified case. Compare enforcement regimes with no affirmative evidence of despair. A specified negative answer defeats the presumption. -/
namespace Talmud.SalvageAndPresumedDespair
open Catalog

def paragraph11 : List String := ["אלא", "אי", "איתמר", "אסיפא", "איתמר", "המציל", "מן", "העכו\"ם", "ומן", "הלסטים", "אם", "נתייאשו", "הבעלים", "אין", "סתמא", "לא"]
def paragraph12 : List String := ["לא", "שנו", "אלא", "עכו\"ם", "משום", "דדייני", "בגיתי", "אבל", "לסטים", "ישראל", "כיון", "דאמרי", "מימר", "מייאש"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayKeep (knownDespair unspecified enforceable : Bool) := knownDespair || (unspecified && !enforceable)

theorem textualCase (d : Bool) :
    ((words.drop 10).take 6 = ["אם", "נתייאשו", "הבעלים", "אין", "סתמא", "לא"] ∧
     (words.drop 20).take 3 = ["משום", "דדייני", "בגיתי"]) ∧
    (mayKeep d (!d) true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    ((words.drop 23).take 7 = ["אבל", "לסטים", "ישראל", "כיון", "דאמרי", "מימר", "מייאש"]) ∧
    (mayKeep false u false ≠ mayKeep false u true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SalvageAndPresumedDespair
