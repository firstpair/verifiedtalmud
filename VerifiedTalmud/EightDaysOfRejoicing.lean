import VerifiedTalmud.Catalog
/-! 71a:7–8. Rava’s case is a first day that falls on Shabbat. Remove that one day from the eight. Count the reply about raw and roasted meat and the reply about what Israelites eat. -/
namespace Talmud.EightDaysOfRejoicing
open Catalog

def paragraph7 : List String := ["מתיב", "רבא", "ההלל", "והשמחה", "שמנה", "ואי", "אמרת", "בעינן", "זביחה", "בשעת", "שמחה", "הא", "זמנין", "סגיאין", "דלא", "משכחת", "לה", "אלא", "שבעה", "כגון", "שחל", "י\"ט", "הראשון", "להיות", "בשבת", "א\"ר", "הונא", "בריה", "דרב", "יהודה", "משמחו", "בשעירי", "הרגלים"]
def paragraph8 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דשעירי", "הרגלים", "חי", "נאכלין", "צלי", "אין", "נאכלין", "ושמחה", "בחי", "ליכא", "ועוד", "כהנים", "אוכלין", "וישראל", "במה", "שמחים", "אלא", "א\"ר", "פפא", "משמחו", "בכסות", "נקיה", "ויין", "ישן"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מתיב", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 57).take 1 = ["פפא"]) else
  false

theorem textualCase (days : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 3 = ["ההלל", "והשמחה", "שמנה"] ∧
     (words.drop 14).take 5 = ["דלא", "משכחת", "לה", "אלא", "שבעה"]) ∧
    (days = 8 → days - 1 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 35).take 3 = ["שתי", "תשובות", "בדבר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EightDaysOfRejoicing
