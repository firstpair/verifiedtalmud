import VerifiedTalmud.Catalog
/-! 45b:2–5. Women may convene by themselves and slaves by themselves. The first flag marks women in the group; the second slaves. Because of licentiousness. -/
namespace Talmud.WomenAndSlavesConveneSeparately
open Catalog

def paragraph2 : List String := ["ת\"ש", "נשים", "מזמנות", "לעצמן", "ועבדים", "מזמנים", "לעצמן", "נשים", "ועבדים", "וקטנים", "אם", "רצו", "לזמן", "אין", "מזמנין", "(והא", "נשים", "אפילו", "מאה)", "והא", "מאה", "נשי", "כתרי", "גברי", "דמיין", "וקתני", "נשים", "מזמנות", "לעצמן", "ועבדים", "מזמנין", "לעצמן"]
def paragraph3 : List String := ["שאני", "התם", "דאיכא", "דעות"]
def paragraph4 : List String := ["א\"ה", "אימא", "סיפא", "נשים", "ועבדים", "אם", "רצו", "לזמן", "אין", "מזמנין", "אמאי", "לא", "והא", "איכא", "דעות"]
def paragraph5 : List String := ["שאני", "התם", "משום", "פריצותא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev mayConvene (women slaves : Bool) := !(women && slaves)

theorem textualCase (w s : Bool) :
    ((words.drop 1).take 6 = ["נשים", "מזמנות", "לעצמן", "ועבדים", "מזמנים", "לעצמן"]) ∧
    (mayConvene w false = true ∧ mayConvene false s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 51).take 4 = ["שאני", "התם", "משום", "פריצותא"]) ∧
    (mayConvene true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WomenAndSlavesConveneSeparately
