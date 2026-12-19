import VerifiedTalmud.Catalog
import VerifiedTalmud.HeiferAndIncompleteLists
/-! 2a:5, 2a:6. Use the Yevamot eligibility test before sunset. Model the three listed materials chosen to avoid susceptibility and to keep the procedure from being treated lightly. Other materials are outside this list. Take the northern side from the sin-offering analogy and the eastern position from facing the entrance. Of the four corners, only the northeast corner marks both features. -/
namespace Talmud.SpecialPrecautionsForTheHeifer
open Catalog

def paragraph5 : List String := ["תקינו", "לה", "רבנן", "כלי", "גללים", "כלי", "אבנים", "וכלי", "אדמה", "דלא", "ליקבלו", "טומאה", "כי", "היכי", "דלא", "ליזלזלו", "בה"]
def paragraph6 : List String := ["מאי", "שנא", "צפונה", "מזרחה", "כיון", "דחטאת", "היא", "וחטאת", "טעונה", "צפונה", "וכתיב", "בה", "(במדבר", "יט,", "ד)", "אל", "נכח", "פני", "אהל", "מועד", "תקינו", "לה", "רבנן", "לשכה", "צפונה", "מזרחה", "כי", "היכי", "דלהוי", "לה", "היכירא"]

def words : List String := paragraph5 ++ paragraph6
def context2ap4 : List String := ["מאי", "טעמא", "כיון", "דטבול", "יום", "כשר", "בפרה", "דתנן", "מטמאין", "היו", "הכהן", "השורף", "את", "הפרה", "ומטבילין", "אותו", "להוציא", "מלבן", "של", "צדוקין", "שהיו", "אומרים", "במעורבי", "השמש", "היתה", "נעשית"]
inductive Material where
  | dung | stone | earth | other
  deriving DecidableEq
def listed (v : Material) := v != .other
def mark (north east : Bool) := north && east

theorem vessels  :
    ((words.drop 3).take 9 = ["כלי", "גללים", "כלי", "אבנים", "וכלי", "אדמה", "דלא", "ליקבלו", "טומאה"]) ∧
    (((context2ap4.drop 2).take 5 = ["כיון", "דטבול", "יום", "כשר", "בפרה"]) ∧ (HeiferAndIncompleteLists.eligible true false false = true ∧ listed .dung = true ∧ listed .stone = true ∧ listed .earth = true ∧ listed .other = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem chamber (n e : Bool) :
    ((words.drop 37).take 6 = ["תקינו", "לה", "רבנן", "לשכה", "צפונה", "מזרחה"]) ∧
    (mark n e = true ↔ n = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

end Talmud.SpecialPrecautionsForTheHeifer
