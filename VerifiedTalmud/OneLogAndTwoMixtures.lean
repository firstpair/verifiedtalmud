import VerifiedTalmud.Catalog
/-! 89a:13–14, 89a:20. Exclude outright omission in the poor person’s case. For a voluntary offering of positive size compare a log per tenth with Rabbi Neḥemya’s one per offering. Agreement at the minimum leaves the other sizes disputed. Test the opening list for bulls, rams and lambs by grouping bulls and rams. Neither the day nor individual versus public ownership breaks a tie. Leave subsequent qualifications about the stage of mixing separate. -/
namespace Talmud.OneLogAndTwoMixtures
open Catalog

def paragraph13 : List String := ["ואידך", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וחס", "רחמנא", "עליה", "לאתויי", "בדלות", "אימא", "לא", "ליבעי", "מינה", "כלל", "ואידך", "לגמרי", "לא", "אשכחן"]
def paragraph14 : List String := ["ורבנן", "האי", "למנחה", "ולוג", "שמן", "מאי", "עבדי", "ליה", "ההוא", "למתנדב", "מנחה", "שלא", "יפחות", "מדבר", "הטעון", "לוג", "ומאי", "ניהו", "עשרון", "ואידך", "תרתי", "שמעת", "מינה:"]
def paragraph20 : List String := ["מתני׳", "מערבין", "נסכי", "פרים", "בנסכי", "אילים", "נסכי", "כבשים", "בנסכי", "כבשים", "של", "יחיד", "בשל", "ציבור"]
def context89ap10 : List String := ["רבי", "נחמיה", "ורבי", "אליעזר", "אומרים", "אפילו", "מנחה", "של", "ששים", "עשרונים", "אין", "לה", "אלא", "לוגה", "שנאמר", "(ויקרא", "יד,", "כא)", "למנחה", "ולוג", "שמן"]
def context89bp1 : List String := ["של", "יום", "בשל", "אמש"]
def context89bp2 : List String := ["אבל", "אין", "מערבין", "נסכי", "כבשים", "בנסכי", "פרים", "ואילים", "ואם", "בללן", "אלו", "בפני", "עצמן", "ואלו", "בפני", "עצמן", "ונתערבו", "כשרים", "אם", "עד", "שלא", "בלל", "פסול"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph20

def byOffering (tenths : Nat) := if tenths = 0 then 0 else 1
def mayMix (firstLamb secondLamb : Bool) := firstLamb == secondLamb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context89ap10.drop 0).take 2 = ["רבי", "נחמיה"]) else
  false

theorem minimum (n : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (context89ap10.drop 5).take 9 = ["אפילו", "מנחה", "של", "ששים", "עשרונים", "אין", "לה", "אלא", "לוגה"] ∧
     (words.drop 11).take 5 = ["אימא", "לא", "ליבעי", "מינה", "כלל"] ∧
     (words.drop 31).take 8 = ["שלא", "יפחות", "מדבר", "הטעון", "לוג", "ומאי", "ניהו", "עשרון"]) ∧
    (0 < n → (byOffering n = n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold byOffering
  split <;> omega

theorem mixtures (a b : Bool) :
    ((context89bp1.drop 0).take 4 = ["של", "יום", "בשל", "אמש"] ∧
     (context89bp2.drop 0).take 8 = ["אבל", "אין", "מערבין", "נסכי", "כבשים", "בנסכי", "פרים", "ואילים"] ∧
     (words.drop 44).take 5 = ["מערבין", "נסכי", "פרים", "בנסכי", "אילים"] ∧
     (words.drop 53).take 4 = ["של", "יחיד", "בשל", "ציבור"]) ∧
    (mayMix a b = true ↔ (a = true ∧ b = true) ∨ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneLogAndTwoMixtures
