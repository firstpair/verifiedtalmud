import VerifiedTalmud.Catalog
/-! 114a:7–8. No concern. Nurses. -/
namespace Talmud.NursingFromGentile
open Catalog

def paragraph7 : List String := ["ת\"ש", "בן", "חבר", "כהן", "שרגיל", "לילך", "אצל", "אבי", "אמו", "כהן", "עם", "הארץ", "אין", "חוששין", "שמא", "יאכילנו", "תרומה", "טמאה", "מצא", "בידו", "פירות", "אין", "זקוק", "לו", "בתרומה", "דרבנן"]
def paragraph8 : List String := ["תא", "שמע", "יונק", "תינוק", "והולך", "מעובדת", "כוכבים", "ומבהמה", "טמאה", "ואין", "חוששין", "ביונק", "שקץ", "ולא", "יאכילנו", "נבלות", "וטרפות", "שקצים", "ורמשים", "ומכולן", "יונק", "מהם", "ואפילו", "בשבת", "ובגדול", "אסור", "אבא", "שאול", "אומר", "נוהגין", "היינו", "שיונקים", "מבהמה", "טהורה", "ביום", "טוב"]

def words : List String := paragraph7 ++ paragraph8
abbrev concern5020 : Bool := false

theorem textualCase  :
    ((words.drop 12).take 6 = ["אין", "חוששין", "שמא", "יאכילנו", "תרומה", "טמאה"]) ∧
    (concern5020 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 5 = ["יונק", "תינוק", "והולך", "מעובדת", "כוכבים"]) ∧
    (concern5020 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NursingFromGentile
