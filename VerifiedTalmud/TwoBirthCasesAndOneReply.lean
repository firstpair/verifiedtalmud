import VerifiedTalmud.Catalog
/-! 51b:1–3. The reply removes passage through the birth canal. Vary the hypothesis about ordinary births while holding the special route fixed. Model the infant and calf replies using the same route distinction but allow the two underlying hypotheses to differ. -/
namespace Talmud.TwoBirthCasesAndOneReply
open Catalog

def paragraph1 : List String := ["מטמא", "בזיבה", "ואי", "ס\"ד", "יש", "בו", "משום", "ריסוקי", "אברים", "איקרי", "כאן", "מבשרו", "ולא", "מחמת", "אונסו"]
def paragraph2 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שיצא", "דרך", "דופן"]
def paragraph3 : List String := ["ת\"ש", "עגל", "שנולד", "בי\"ט", "שוחטין", "אותו", "בי\"ט", "ה\"נ", "כגון", "שיצא", "דרך", "דופן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev concern (ordinary susceptible : Bool) := ordinary && susceptible

theorem textualCase (h : Bool) :
    ((words.drop 11).take 4 = ["מבשרו", "ולא", "מחמת", "אונסו"] ∧
     (words.drop 18).take 4 = ["כגון", "שיצא", "דרך", "דופן"]) ∧
    (concern false h = false ∧ concern true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i c : Bool) :
    ((words.drop 23).take 3 = ["עגל", "שנולד", "בי\"ט"] ∧
     (words.drop 29).take 5 = ["ה\"נ", "כגון", "שיצא", "דרך", "דופן"]) ∧
    ((concern false i, concern false c) = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.TwoBirthCasesAndOneReply
