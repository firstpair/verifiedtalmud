import VerifiedTalmud.Catalog
/-! 46b:1–2. The flags mark a courtyard large enough to divide and the Rabbis’ view. If it is not divisible, all agree it is permitted. The flags mark public property like a synagogue and two who vowed against each other. Though indivisible, both are forbidden in it. -/
namespace Talmud.DivisibleCourtyardAndTheSynagogue
open Catalog

def paragraph1 : List String := ["מחלוקת", "שיש", "בה", "כדי", "חלוקה", "אבל", "אין", "בה", "כדי", "חלוקה", "דברי", "הכל", "מותר"]
def paragraph2 : List String := ["א\"ל", "רב", "יוסף", "הרי", "בית", "הכנסת", "דכמי", "שאין", "בו", "כדי", "חלוקה", "דמי", "ותנן", "שניהן", "אסורין", "בדבר", "של", "אותה", "העיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (divisible : Bool) (rabbisView : Bool) : Bool := !divisible || !rabbisView
abbrev synagogueForbidden (publicProperty bothVowed : Bool) : Bool := publicProperty && bothVowed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 14).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 8 = ["אבל", "אין", "בה", "כדי", "חלוקה", "דברי", "הכל", "מותר"]) ∧
    (permitted d r = false ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 7 = ["ותנן", "שניהן", "אסורין", "בדבר", "של", "אותה", "העיר"]) ∧
    (synagogueForbidden p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.DivisibleCourtyardAndTheSynagogue
