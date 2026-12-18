import VerifiedTalmud.Catalog
/-! 69a:5–6. The flag says whether he desecrates Shabbat publicly. Private versus public. -/
namespace Talmud.PrivateOrPublicDesecrator
open Catalog

def paragraph5 : List String := ["אמר", "מר", "ר'", "יהודה", "אומר", "בלשון", "אחרת", "מהרו", "ועשו", "צורכיכם", "במבוי", "עד", "שלא", "תחשך", "ויאסר", "עליכם", "אלמא", "נכרי", "הוא", "והא", "אנן", "עד", "שלא", "יוציא", "תנן"]
def paragraph6 : List String := ["אימא", "עד", "שלא", "יוציא", "היום", "ואיבעית", "אימא", "לא", "קשיא", "כאן", "במומר", "לחלל", "שבתות", "בצנעא", "כאן", "במומר", "לחלל", "שבתות", "בפרהסיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayRenounce3245 (publicly : Bool) : Bool := !publicly

theorem textualCase  :
    ((words.drop 16).take 9 = ["אלמא", "נכרי", "הוא", "והא", "אנן", "עד", "שלא", "יוציא", "תנן"]) ∧
    (mayRenounce3245 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 10 = ["כאן", "במומר", "לחלל", "שבתות", "בצנעא", "כאן", "במומר", "לחלל", "שבתות", "בפרהסיא"]) ∧
    (mayRenounce3245 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrivateOrPublicDesecrator
