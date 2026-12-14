import VerifiedTalmud.Catalog
/-! 71a:9–12. The first flag selects Beit Hillel’s view; the second says the renunciation takes place after nightfall on Shabbat. Rabbi Yoḥanan cites the mishna in which Beit Shammai allow it only while it is still day. The Gemara concludes that for Beit Hillel renunciation is mere withdrawal from a domain, which is permitted on Shabbat, so the time does not matter. -/
namespace Talmud.RenouncingRightsShammaiAndHillel
open Catalog

def paragraph9 : List String := ["ר'", "יוחנן", "אמר", "מתני'", "מני", "ב\"ש", "היא", "דאמרי", "אין", "ביטול", "רשות", "בשבת", "דתנן", "מאימתי", "נותנין", "רשות", "ב\"ש", "אומרים", "מבעוד", "יום", "וב\"ה", "אומרים", "משתחשך"]
def paragraph10 : List String := ["אמר", "עולא", "מ\"ט", "דב\"ה", "נעשה", "כאומר", "כלך", "אצל", "יפות"]
def paragraph11 : List String := ["אמר", "אביי", "מת", "נכרי", "בשבת", "מאי", "כלך", "אצל", "יפות", "איכא"]
def paragraph12 : List String := ["אלא", "הכא", "בהא", "קמיפלגי", "דב\"ש", "סברי", "ביטול", "רשות", "מיקנא", "רשותא", "הוא", "ומיקנא", "רשותא", "בשבת", "אסור", "וב\"ה", "סברי", "אסתלוקי", "רשותא", "בעלמא", "הוא", "ואסתלוקי", "רשותא", "בשבת", "שפיר", "דמי:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev mayRenounce (hillelView afterNightfall : Bool) : Bool := hillelView || !afterNightfall

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «ulla» then decide ((words.drop 23).take 2 = ["אמר", "עולא"]) else
  if p = «abaye» then decide ((words.drop 32).take 3 = ["אמר", "אביי", "מת"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["מאימתי", "נותנין", "רשות"]) ∧
    (mayRenounce false n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 63).take 5 = ["ואסתלוקי", "רשותא", "בשבת", "שפיר", "דמי:"]) ∧
    (mayRenounce true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RenouncingRightsShammaiAndHillel
