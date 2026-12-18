import VerifiedTalmud.Catalog
/-! 115a:8–11. The flag says whether it was fit at the entrance of the Tent. The flag selects Rabbi Eliezer, who compares the guilt offering to the sin offering. -/
namespace Talmud.LackingTimeOutsideTheCourtyard
open Catalog

def paragraph8 : List String := ["ת\"ש", "יכול", "שאני", "מרבה", "עולת", "מחוסר", "זמן", "בגופה", "וחטאת", "בין", "בגופה", "בין", "בבעלים"]
def paragraph9 : List String := ["ת\"ל", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "כל", "שאינו", "ראוי", "לבא", "בפתח", "אהל", "מועד", "אין", "חייבין", "עליהן", "ואילו", "אשם", "שיירא"]
def paragraph10 : List String := ["במאי", "עסקינן", "אילימא", "לשמו", "אשם", "נמי", "ליפטריה", "אלא", "לאו", "שלא", "לשמו"]
def paragraph11 : List String := ["לעולם", "שלא", "לשמו", "ור\"א", "היא", "דמקיש", "אשם", "לחטאת", "תנא", "עיקר", "וכ\"ש", "לטפל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev liable2396 (fitAtEntrance : Bool) : Bool := fitAtEntrance
abbrev guiltLikeSin2396 (eliezer : Bool) : Bool := eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 48).take 2 = ["ור\"א", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 10 = ["כל", "שאינו", "ראוי", "לבא", "בפתח", "אהל", "מועד", "אין", "חייבין", "עליהן"]) ∧
    (liable2396 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 50).take 3 = ["דמקיש", "אשם", "לחטאת"]) ∧
    (guiltLikeSin2396 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LackingTimeOutsideTheCourtyard
