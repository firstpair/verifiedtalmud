import VerifiedTalmud.Catalog
/-! 80b:8–13. The flags mark that she awaits the levir and that she committed adultery. She is forbidden to the levir only when both hold. Rav Hamnuna is left unnamed (his two catalog entries cannot yet be told apart). The flags mark that she married someone else and that she could be mistaken for a woman whose husband went overseas. Only marriage creates that confusion. -/
namespace Talmud.WaitingWidowWhoCommittedAdultery
open Catalog

def paragraph8 : List String := ["כל", "עריות", "שאמרו", "כו':", "נישאו", "אין", "זינו", "לא"]
def paragraph9 : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "המנונא", "דאמר", "רב", "המנונא", "שומרת", "יבם", "שזינתה", "אסורה", "ליבמה"]
def paragraph10 : List String := ["לא", "נישאו", "וה\"ה", "לזינו", "והאי", "דקתני", "נישאו", "לישנא", "מעליא", "נקט"]
def paragraph11 : List String := ["ואיכא", "דאמרי", "נישאו", "וה\"ה", "לזינו"]
def paragraph12 : List String := ["לימא", "מסייע", "ליה", "לרב", "המנונא", "דא\"ר", "המנונא", "שומרת", "יבם", "שזינתה", "אסורה", "ליבמה"]
def paragraph13 : List String := ["לא", "נישאו", "דווקא", "משום", "דמיחלפא", "באשה", "שהלך", "בעלה", "למדינת", "הים:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev forbiddenToLevir (waitingForLevir adultery : Bool) : Bool := waitingForLevir && adultery
abbrev mistakenFor (marriedAgain husbandOverseas : Bool) : Bool := marriedAgain && husbandOverseas

theorem textualCase (w a : Bool) :
    ((words.drop 16).take 5 = ["שומרת", "יבם", "שזינתה", "אסורה", "ליבמה"]) ∧
    (forbiddenToLevir w a = true ↔ w = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (m h : Bool) :
    ((words.drop 52).take 4 = ["דמיחלפא", "באשה", "שהלך", "בעלה"]) ∧
    (mistakenFor m h = true ↔ m = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.WaitingWidowWhoCommittedAdultery
