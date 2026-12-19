import VerifiedTalmud.Catalog
/-! 5a:10–11. The flag says whether an apostate. Accepted. -/
namespace Talmud.SinnersOffering
open Catalog

def paragraph10 : List String := ["מיתיבי", "(ויקרא", "א,", "ב)", "מכם", "ולא", "כולכם", "להוציא", "את", "המומר", "מכם", "בכם", "חלקתי", "ולא", "באומות", "מן", "הבהמה", "להביא", "בני", "אדם", "שדומים", "לבהמה", "מכאן", "אמרו", "מקבלין", "קרבנות", "מפושעי", "ישראל", "כדי", "שיחזרו", "בהן", "בתשובה", "חוץ", "מן", "המומר", "ומנסך", "את", "היין", "ומחלל", "שבתות", "בפרהסיא"]
def paragraph11 : List String := ["הא", "גופא", "קשיא", "אמרת", "מכם", "ולא", "כולכם", "להוציא", "את", "המומר", "והדר", "תני", "מקבלין", "קרבנות", "מפושעי", "ישראל"]

def words : List String := paragraph10 ++ paragraph11
abbrev accepted3807 (apostate : Bool) : Bool := !apostate

theorem textualCase  :
    ((words.drop 4).take 6 = ["מכם", "ולא", "כולכם", "להוציא", "את", "המומר"]) ∧
    (accepted3807 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 6 = ["והדר", "תני", "מקבלין", "קרבנות", "מפושעי", "ישראל"]) ∧
    (accepted3807 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinnersOffering
