import VerifiedTalmud.Catalog
/-! 33a:1–2. Shevut and negative. Not only. -/
namespace Talmud.NotCutShofarOnFestival
open Catalog

def paragraph1 : List String := ["ואין", "חותכין", "אותו", "בין", "בדבר", "שהוא", "משום", "שבות", "ובין", "בדבר", "שהוא", "משום", "לא", "תעשה:", "משום", "שבות", "מגלא", "לא", "תעשה", "סכינא"]
def paragraph2 : List String := ["השתא", "משום", "שבות", "אמרת", "לא", "לא", "תעשה", "מיבעיא", "זו", "ואין", "צריך", "לומר", "זו", "קתני:"]

def words : List String := paragraph1 ++ paragraph2
abbrev cut4865 : Bool := false

theorem textualCase  :
    ((words.drop 14).take 6 = ["משום", "שבות", "מגלא", "לא", "תעשה", "סכינא"]) ∧
    (cut4865 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 6 = ["זו", "ואין", "צריך", "לומר", "זו", "קתני:"]) ∧
    (cut4865 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotCutShofarOnFestival
