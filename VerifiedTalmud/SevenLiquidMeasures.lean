import VerifiedTalmud.Catalog
/-! 88a:13–14. Take two communal layings of hands and seven liquid measures. The second answer keeps the number seven while allowing fewer vessels with gradations. -/
namespace Talmud.SevenLiquidMeasures
open Catalog

def paragraph13 : List String := ["אמר", "מר", "ואת", "מי", "אביא", "תחתיו", "לא", "סגיא", "דלא", "מעייל", "כדאמר", "רבינא", "גמירי", "שתי", "סמיכות", "בציבור", "הכא", "נמי", "גמירי", "דשבע", "מדות", "של", "לח", "היו", "במקדש"]
def paragraph14 : List String := ["ר'", "אלעזר", "בר'", "צדוק", "אומר", "שנתות", "היו", "בהין", "ולית", "ליה", "שבע", "מדות", "לית", "ליה", "ואי", "בעית", "אימא", "מאי", "שבע", "מדות", "שבע", "מדידות:"]

def words : List String := paragraph13 ++ paragraph14


theorem textualCase (s m : Nat) :
    ((words.drop 12).take 4 = ["גמירי", "שתי", "סמיכות", "בציבור"]) ∧
    (s = 2 → m = 7 → m - s = 5 ∧ s < m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m v : Nat) :
    ((words.drop 42).take 5 = ["מאי", "שבע", "מדות", "שבע", "מדידות:"]) ∧
    (m = 7 → v ≤ m → v ≤ 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenLiquidMeasures
