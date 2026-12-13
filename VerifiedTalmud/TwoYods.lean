import VerifiedTalmud.Catalog
/-! 78a:1. TEXT Spelling and unit of measure. -/
namespace Talmud.TwoYods
open Catalog

def words : List String := ["אמר", "רב", "יצחק", "בר", "אבדימי", "תהיינה", "כתיב", "אימא", "עשרה", "קפיזי", "אמר", "רבא", "בעשרונות", "דבר", "הכתוב"]

def evidence (a b : Person) := a = «rav-yitzhak-b-avudimi» ∧ b = «rava» ∧ words[5]? = some "תהיינה" ∧
  words[12]? = some "בעשרונות"
def countY := ((words[5]?.getD "").toList.filter (· == 'י')).length

theorem spelling : evidence «rav-yitzhak-b-avudimi» «rava» ∧ countY = 2 := by unfold evidence; decide

theorem units (n : Nat) (h : evidence «rav-yitzhak-b-avudimi» «rava» ∧ n = (countY-1)*10) :
    n = 10 ∧ n/10 = 1 := by rw [h.2, spelling.2]; decide

end Talmud.TwoYods
