import VerifiedTalmud.Catalog
/-! 29a:9–10. Either flag suffices for being set in the Land of Israel: coming briefly for Torah, as the mountains did, or being a place where Torah is read and taught. Rabbi Elazar HaKappar, who is abbreviated in the citation, is not linked. The first flag marks haughtiness and the second a bodily defect. Rav Ashi adds the haughty person to the blemished. -/
namespace Talmud.MountainsBeforeSinai
open Catalog

def paragraph9 : List String := ["תניא", "ר\"א", "הקפר", "אומר", "עתידין", "בתי", "כנסיות", "ובתי", "מדרשות", "שבבבל", "שיקבעו", "בא\"י", "שנאמר", "(ירמיהו", "מו,", "יח)", "כי", "כתבור", "בהרים", "וככרמל", "בים", "יבא", "והלא", "דברים", "ק\"ו", "ומה", "תבור", "וכרמל", "שלא", "באו", "אלא", "לפי", "שעה", "ללמוד", "תורה", "נקבעים", "בארץ", "ישראל", "בתי", "כנסיות", "ובתי", "מדרשות", "שקורין", "ומרביצין", "בהן", "תורה", "עאכ\"ו"]
def paragraph10 : List String := ["דרש", "בר", "קפרא", "מאי", "דכתיב", "(תהלים", "סח,", "יז)", "למה", "תרצדון", "הרים", "גבנונים", "יצתה", "בת", "קול", "ואמרה", "להם", "למה", "תרצו", "דין", "עם", "סיני", "כולכם", "בעלי", "מומים", "אתם", "אצל", "סיני", "כתיב", "הכא", "גבנונים", "וכתיב", "התם", "(ויקרא", "כא,", "כ)", "או", "גבן", "או", "דק", "אמר", "רב", "אשי", "ש\"מ", "האי", "מאן", "דיהיר", "בעל", "מום", "הוא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev established (cameBrieflyForTorah torahReadAndTaught : Bool) := cameBrieflyForTorah || torahReadAndTaught
abbrev blemished (haughty bodilyDefect : Bool) := haughty || bodilyDefect

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 47).take 3 = ["דרש", "בר", "קפרא"]) else
  if p = «rav-ashi» then decide ((words.drop 87).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 10 = ["שלא", "באו", "אלא", "לפי", "שעה", "ללמוד", "תורה", "נקבעים", "בארץ", "ישראל"]) ∧
    (established true r = true ∧ (established false r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h d : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 91).take 6 = ["האי", "מאן", "דיהיר", "בעל", "מום", "הוא:"]) ∧
    (blemished h d = false ↔ (h = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.MountainsBeforeSinai
