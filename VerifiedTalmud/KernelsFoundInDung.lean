import VerifiedTalmud.Catalog
/-! 69a:11–13. The first flag says he thought of eating them, the second that he gathered them to eat. Thought alone does not make them food; gathering them for eating does. So Rami bar Ḥama cannot be asking about this. The first flag says they are repulsive, the second that they are weak. Sowing removes the repulsiveness but not the weakness; so the grain is fit after sowing exactly when the bar was repulsiveness and not weakness. The question is left unresolved. -/
namespace Talmud.KernelsFoundInDung
open Catalog

def paragraph11 : List String := ["בעי", "רמי", "בר", "חמא", "חטין", "שבגללי", "בקר", "ושעורין", "שבגללי", "בהמה", "מהו", "למאי", "אילימא", "לטמויי", "טומאת", "אוכלין", "תנינא", "חטין", "שברעי", "בקר", "ושעורין", "שבגללי", "בהמה", "חישב", "עליהן", "לאכילה", "אין", "מטמא", "טומאת", "אוכלין", "לקטן", "לאכילה", "מטמא", "טומאת", "אוכלין"]
def paragraph12 : List String := ["אלא", "למנחות", "פשיטא", "דלא", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך", "הירצך", "או", "הישא", "פניך"]
def paragraph13 : List String := ["לא", "צריכא", "דנקטינהו", "וזרעינהו", "וקא", "בעי", "לאיתויי", "מנחות", "מינייהו", "מאי", "משום", "דמאיסותא", "הוא", "וכיון", "דזרעינהו", "אזדא", "למאיסותייהו", "או", "דלמא", "משום", "כחישותא", "הוא", "והשתא", "נמי", "כחושה", "תיקו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev foodImpurity (thoughtOfEating gatheredToEat : Bool) : Bool := gatheredToEat
abbrev fitForMealOffering (repulsive weak : Bool) : Bool := !repulsive && !weak

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 5 = ["בעי", "רמי", "בר", "חמא", "חטין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 23).take 10 = ["חישב", "עליהן", "לאכילה", "אין", "מטמא", "טומאת", "אוכלין", "לקטן", "לאכילה", "מטמא"]) ∧
    (foodImpurity true false = false ∧ foodImpurity t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 59).take 7 = ["משום", "דמאיסותא", "הוא", "וכיון", "דזרעינהו", "אזדא", "למאיסותייהו"]) ∧
    (fitForMealOffering false w = !w ∧ fitForMealOffering true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.KernelsFoundInDung
