import VerifiedTalmud.Catalog
/-! 67b:13–14. Number the stages by the days named, one, two and three. Abaye reports the remedy from his mother, who is not named. The instruction appears once in the main remedy and once in the alternative that begins with eating leeks. -/
namespace Talmud.SunstrokeRemedyDays
open Catalog

def paragraph13 : List String := ["אמר", "אביי", "אמרה", "לי", "אם", "לשימשא", "בת", "יומא", "כוזא", "דמיא", "בת", "תרי", "יומי", "סיכורי", "בת", "תלתא", "יומי", "בשרא", "סומקא", "אגומרי", "וחמרא", "מרקא", "לשימשא", "עתיקתא", "ליתי", "תרנגולתא", "אוכמתי", "וליקרעה", "שתי", "וערב", "וליגלחיה", "למציעתא", "דרישיה", "ולותביה", "עילויה", "וננחיה", "עילויה", "עד", "דמיסרך"]
def paragraph14 : List String := ["ולינחות", "וליקום", "במיא", "עד", "צואריה", "עד", "דחליש", "עלמא", "עילויה", "ולימוד", "ולסליק", "וליתיב", "ואי", "לא", "ליכול", "כרתי", "ולינחות", "וליקום", "במיא", "עד", "צואריה", "עד", "דחליש", "עלמא", "עילויה", "ולימוד", "ולסליק", "וליתיב"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 11 = ["בת", "יומא", "כוזא", "דמיא", "בת", "תרי", "יומי", "סיכורי", "בת", "תלתא", "יומי"]) ∧
    (a = 1 → b = 2 → c = 3 → a < b ∧ b < c ∧ a + b + c = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m alt : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 51).take 9 = ["ואי", "לא", "ליכול", "כרתי", "ולינחות", "וליקום", "במיא", "עד", "צואריה"]) ∧
    (m = 1 → alt = 1 → m + alt = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SunstrokeRemedyDays
