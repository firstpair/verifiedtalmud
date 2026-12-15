import VerifiedTalmud.Catalog
/-! 77a:12–14. From “if it be found in his hand”, read “found anywhere”; the second flag marks the theft case. Divorce is against her will, theft carries a penalty; neither feature is shared, so one case could not be learned from the other. The first flag marks divorce against her will, the second the penalty. -/
namespace Talmud.YardActsForDivorceAndTheft
open Catalog

def paragraph12 : List String := ["ותניא", "נמי", "הכי", "גבי", "גנב", "ידו", "אין", "לי", "אלא", "ידו", "גגו", "חצרו", "וקרפיפו", "מנין", "ת\"ל", "(שמות", "כב,", "ג)", "המצא", "תמצא", "מכל", "מקום"]
def paragraph13 : List String := ["וצריכא", "דאי", "אשמועי'", "גט", "משום", "דבעל", "כרחה", "מגרשה", "אבל", "גנב", "דליתיה", "בעל", "כורחיה", "אימא", "לא"]
def paragraph14 : List String := ["ואי", "אשמועינן", "גנב", "משום", "דקנסיה", "רחמנא", "אבל", "גט", "אימא", "לא", "צריכא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev yardCounts (divorce theft : Bool) : Bool := divorce || theft
abbrev learnable (againstWill penalized : Bool) : Bool := againstWill && penalized

theorem textualCase (d : Bool) :
    ((words.drop 18).take 4 = ["המצא", "תמצא", "מכל", "מקום"]) ∧
    (yardCounts d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    ((words.drop 26).take 4 = ["משום", "דבעל", "כרחה", "מגרשה"]) ∧
    (learnable true false = false ∧ learnable false true = false ∧ yardCounts true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YardActsForDivorceAndTheft
