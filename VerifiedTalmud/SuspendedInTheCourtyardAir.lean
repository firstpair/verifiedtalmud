import VerifiedTalmud.Catalog
/-! 17a:2–5. First flag: he is in a place where one can bow; second: the tradition of delay applies to any presence inside. If the delay is the time of bowing, it does not apply to one who cannot bow; if it applies to all presence inside, it does. Rav Ashi raises similar questions, all left unresolved. The flag marks the long route, the number the time he takes. Leaving by the short route exempts him even if he walks heel to toe all day; the long route makes him liable. -/
namespace Talmud.SuspendedInTheCourtyardAir
open Catalog

def paragraph2 : List String := ["בעי", "רבא", "תלה", "עצמו", "באויר", "עזרה", "מהו", "כי", "גמירי", "שהייה", "שהייה", "דבת", "השתחואה", "דלאו", "בת", "השתחואה", "לא", "גמירי", "או", "דלמא", "בפנים", "שהייה", "גמירי", "ל\"ש", "דבת", "השתחואה", "ול\"ש", "דלאו", "בת", "השתחואה", "תיקו"]
def paragraph3 : List String := ["בעי", "רב", "אשי", "טימא", "עצמו", "במזיד", "מהו", "באונס", "גמירי", "שהייה", "במזיד", "לא", "גמירי", "שהייה", "או", "דלמא", "בפנים", "גמירי", "שהייה", "ל\"ש", "באונס", "ול\"ש", "במזיד", "תיקו"]
def paragraph4 : List String := ["בעי", "רב", "אשי", "נזיר", "בקבר", "בעי", "שהייה", "למלקות", "או", "אינו", "צריך", "בפנים", "גמירי", "שהייה", "בחוץ", "לא", "גמירי", "שהייה", "או", "דלמא", "באונס", "גמירי", "שהייה", "לא", "שנא", "בפנים", "ול\"ש", "בחוץ", "תיקו:"]
def paragraph5 : List String := ["בא", "לו", "בארוכה", "חייב", "בקצרה", "פטור", "וכו':", "אמר", "רבא", "קצרה", "שאמרו", "אפי'", "עקב", "בצד", "גודל", "ואפי'", "כל", "היום", "כולו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev delayRequired (canBow insideRule : Bool) : Bool := canBow || insideRule
abbrev liable (longRoute : Bool) (time : Nat) : Bool := longRoute

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 5 = ["תלה", "עצמו", "באויר", "עזרה", "מהו"]) ∧
    (delayRequired true i = true ∧ delayRequired false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 93).take 10 = ["קצרה", "שאמרו", "אפי'", "עקב", "בצד", "גודל", "ואפי'", "כל", "היום", "כולו"]) ∧
    (liable false t = false ∧ liable true t = true) := by
  refine ⟨by decide, ?_⟩
  simp [liable]

end Talmud.SuspendedInTheCourtyardAir
