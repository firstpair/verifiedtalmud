import VerifiedTalmud.Catalog
/-! 8b:15–16. Take the stated minimum and maximum. The paragraph gives the eighth day as the earliest and the twelfth as the latest. -/
namespace Talmud.FullMonthsAndCircumcisionLimits
open Catalog

def paragraph15 : List String := ["מתני׳", "אין", "פוחתין", "מארבעה", "חדשים", "המעוברים", "בשנה", "ולא", "נראה", "יתר", "על", "שמונה", "שתי", "הלחם", "אין", "נאכלין", "פחות", "משנים", "ולא", "יתר", "על", "שלשה", "לחם", "הפנים", "אין", "נאכל", "פחות", "מט'", "ולא", "יתר", "על", "אחד", "עשר"]
def paragraph16 : List String := ["אין", "קטן", "נימול", "פחות", "מח'", "ולא", "יתר", "על", "שנים", "עשר:"]

def words : List String := paragraph15 ++ paragraph16


theorem textualCase (lo hi : Nat) :
    ((words.drop 1).take 11 = ["אין", "פוחתין", "מארבעה", "חדשים", "המעוברים", "בשנה", "ולא", "נראה", "יתר", "על", "שמונה"]) ∧
    (lo = 4 → hi = 8 → hi - lo = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (lo hi : Nat) :
    ((words.drop 33).take 3 = ["אין", "קטן", "נימול"]) ∧
    (lo = 8 → hi = 12 → hi - lo = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FullMonthsAndCircumcisionLimits
