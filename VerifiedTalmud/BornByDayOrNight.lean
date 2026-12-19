import VerifiedTalmud.Catalog
/-! 8a:5. The flag says whether by day. Births by night. -/
namespace Talmud.BornByDayOrNight
open Catalog

def words : List String := ["כל", "שתשמישו", "ביום", "יולד", "ביום", "בלילה", "יולד", "בלילה", "כל", "שתשמישו", "בין", "ביום", "בין", "בלילה", "יולד", "בין", "ביום", "בין", "בלילה"]

abbrev dayBirth4185 (dayMating : Bool) : Bool := dayMating

theorem textualCase  :
    ((words.drop 0).take 5 = ["כל", "שתשמישו", "ביום", "יולד", "ביום"]) ∧
    (dayBirth4185 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["בלילה", "יולד", "בלילה"]) ∧
    (dayBirth4185 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BornByDayOrNight
