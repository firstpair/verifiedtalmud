import VerifiedTalmud.Catalog
/-! 26a:15, 26a:16. Treat the proposed reading of the reference to the husband as an extra bar. Remove that bar while holding all unrelated eligibility conditions fixed. Compare the rejected extra bar for an already forbidden relationship with the following exclusion concerning a minor. Hold other qualifications constant. -/
namespace Talmud.TwoAssumptionsRejectedInTheWarnings
open Catalog

def paragraph15 : List String := ["אשת", "סריס", "שותה", "פשיטא", "מהו", "דתימא", "מבלעדי", "אישך", "אמר", "רחמנא", "והאי", "לאו", "בר", "הכי", "הוא", "קא", "משמע", "לן"]
def paragraph16 : List String := ["על", "ידי", "כל", "עריות", "מקנין", "פשיטא"]
def context26bp1 : List String := ["מהו", "דתימא", "(במדבר", "ה,", "יג)", "נטמאה", "נטמאה", "שני", "פעמים", "אחד", "לבעל", "ואחד", "לבועל", "היכא", "דקא", "מיתסרא", "בהא", "זנות", "אבל", "הא", "הואיל", "ואסורה", "וקיימא", "אימא", "לא", "קא", "משמע", "לן"]
def context26bp2 : List String := ["חוץ", "מן", "הקטן", "[וכו']", "איש", "אמר", "רחמנא", "ולא", "קטן", "ושאינו", "איש", "למעוטי", "מאי", "אילימא", "למעוטי", "שחוף", "והאמר", "שמואל", "שחוף", "מקנין", "על", "ידו", "ופוסל", "בתרומה"]
def words : List String := paragraph15 ++ paragraph16

def narrowed (eligible excluded : Bool) := eligible && !excluded

theorem wifeOfAEunuch (e : Bool) :
    ((words.drop 0).take 3 = ["אשת", "סריס", "שותה"] ∧
     (words.drop 10).take 8 = ["והאי", "לאו", "בר", "הכי", "הוא", "קא", "משמע", "לן"]) ∧
    (narrowed e true ≠ narrowed e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem priorProhibition (minor prior : Bool) :
    ((context26bp1.drop 18).take 10 = ["אבל", "הא", "הואיל", "ואסורה", "וקיימא", "אימא", "לא", "קא", "משמע", "לן"] ∧
     (context26bp2.drop 4).take 5 = ["איש", "אמר", "רחמנא", "ולא", "קטן"] ∧
     (words.drop 18).take 6 = ["על", "ידי", "כל", "עריות", "מקנין", "פשיטא"]) ∧
    (narrowed (!minor) prior ≠ !minor ↔ prior = true ∧ minor = false) := by
  refine ⟨by decide, ?_⟩
  cases minor <;> cases prior <;> decide

end Talmud.TwoAssumptionsRejectedInTheWarnings
