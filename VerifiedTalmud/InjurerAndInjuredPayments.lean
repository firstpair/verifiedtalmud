import VerifiedTalmud.Catalog
/-! 15a:10–11. Life lost. Both. -/
namespace Talmud.InjurerAndInjuredPayments
open Catalog

def paragraph10 : List String := ["ואי", "אשמעינן", "כופר", "משום", "דאיכא", "איבוד", "נשמה", "אבל", "הני", "תרתי", "דליכא", "איבוד", "נשמה", "אימא", "לא", "צריכא"]
def paragraph11 : List String := ["הניזק", "והמזיק", "בתשלומין"]

def words : List String := paragraph10 ++ paragraph11
abbrev needed5004 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["משום", "דאיכא", "איבוד", "נשמה"]) ∧
    (needed5004 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["הניזק", "והמזיק", "בתשלומין"]) ∧
    (needed5004 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InjurerAndInjuredPayments
