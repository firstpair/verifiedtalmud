import VerifiedTalmud.Catalog
/-! 83b:1–8. Seven quarters plus. Healthy. -/
namespace Talmud.DoughOfWildernessHealthy
open Catalog

def paragraph1 : List String := ["כדי", "עיסותיכם", "וכמה", "עיסותיכם", "כדי", "עיסת", "המדבר", "וכמה", "עיסת", "המדבר"]
def paragraph2 : List String := ["דכתיב", "(שמות", "טז,", "לו)", "והעומר", "עשירית", "האיפה", "הוא", "מכאן", "אמרו", "ז'", "רבעים", "קמח", "ועוד", "חייבת", "בחלה", "שהן", "ו'", "של", "ירושלמית", "שהן", "ה'", "של", "ציפורי"]
def paragraph3 : List String := ["מכאן", "אמרו", "האוכל", "כמדה", "זו", "ה\"ז", "בריא", "ומבורך", "יתר", "על", "כן", "רעבתן", "פחות", "מכאן", "מקולקל", "במעיו:"]
def paragraph4 : List String := ["מתני׳", "אנשי", "חצר", "ואנשי", "מרפסת", "ששכחו", "ולא", "עירבו", "כל", "שגבוה", "י'", "טפחים", "למרפסת", "פחות", "מכאן", "לחצר"]
def paragraph5 : List String := ["חוליית", "הבור", "והסלע", "גבוהים", "עשרה", "טפחים", "למרפסת", "פחות", "מכאן", "לחצר"]
def paragraph6 : List String := ["בד\"א", "בסמוכה", "אבל", "במופלגת", "אפילו", "גבוה", "י'", "טפחים", "לחצר", "ואיזו", "היא", "סמוכה", "כל", "שאינה", "רחוקה", "ארבעה", "טפחים:"]
def paragraph7 : List String := ["גמ׳", "פשיטא", "לזה", "בפתח", "ולזה", "בפתח", "היינו", "חלון", "שבין", "שתי", "חצירות"]
def paragraph8 : List String := ["לזה", "בזריקה", "ולזה", "בזריקה", "היינו", "כותל", "שבין", "ב'", "חצירות", "לזה", "בשלשול", "ולזה", "בשלשול", "היינו", "חריץ", "שבין", "ב'", "חצירות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev quarters5203 : Nat := 7

theorem textualCase  :
    ((words.drop 18).take 8 = ["מכאן", "אמרו", "ז'", "רבעים", "קמח", "ועוד", "חייבת", "בחלה"]) ∧
    (quarters5203 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 6 = ["האוכל", "כמדה", "זו", "ה\"ז", "בריא", "ומבורך"]) ∧
    (quarters5203 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoughOfWildernessHealthy
