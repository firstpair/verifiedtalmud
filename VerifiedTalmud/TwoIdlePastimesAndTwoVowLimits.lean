import VerifiedTalmud.Catalog
/-! 61b:8–9. Formalize the two arguments about idleness as differing on an occupied but nonworking person. This compares Rabbi Eliezer’s and Rabban Shimon ben Gamliel’s stated rationales, not a claim about actual behavior. For the vow of abstention take each stated maximum as inclusive. Two weeks falls within the school of Shammai’s allowance alone. -/
namespace Talmud.TwoIdlePastimesAndTwoVowLimits
open Catalog

def paragraph8 : List String := ["רשב\"ג", "אומר", "וכו':", "היינו", "תנא", "קמא", "איכא", "בינייהו", "דמיטללא", "בגורייתא", "קיטנייתא", "ונדרשיר:"]
def paragraph9 : List String := ["מתני׳", "המדיר", "את", "אשתו", "מתשמיש", "המטה", "ב\"ש", "אומרים", "שתי", "שבתות", "בית", "הלל", "אומרים", "שבת", "אחת"]

def words : List String := paragraph8 ++ paragraph9
def context61bp4 : List String := ["ר'", "אליעזר", "אומר", "אפילו", "הכניסה", "לו", "מאה", "שפחות:", "אמר", "רב", "מלכיו", "אמר", "רב", "אדא", "בר", "אהבה", "הלכה", "כרבי", "אליעזר"]
def context61bp8 : List String := ["רשב\"ג", "אומר", "וכו':", "היינו", "תנא", "קמא", "איכא", "בינייהו", "דמיטללא", "בגורייתא", "קיטנייתא", "ונדרשיר:"]
def concern (gamliel occupied productive : Bool) :=
  !productive && (!gamliel || !occupied)
def withinLimit (shammai : Bool) (weeks : Nat) :=
  weeks ≤ (if shammai then 2 else 1)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context61bp4.drop 0).take 3 = ["ר'", "אליעזר", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context61bp8.drop 0).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (occupied work : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 3 = ["היינו", "תנא", "קמא"] ∧
     (words.drop 8).take 4 = ["דמיטללא", "בגורייתא", "קיטנייתא", "ונדרשיר:"]) ∧
    (concern false occupied work ≠ concern true occupied work ↔ occupied = true ∧ work = false) := by
  refine ⟨by decide, ?_⟩
  cases occupied <;> cases work <;> decide

theorem consequence (n : Nat) :
    ((words.drop 13).take 5 = ["המדיר", "את", "אשתו", "מתשמיש", "המטה"] ∧
     (words.drop 20).take 7 = ["שתי", "שבתות", "בית", "הלל", "אומרים", "שבת", "אחת"]) ∧
    ((withinLimit true n ∧ ¬withinLimit false n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold withinLimit
  simp
  omega

end Talmud.TwoIdlePastimesAndTwoVowLimits
