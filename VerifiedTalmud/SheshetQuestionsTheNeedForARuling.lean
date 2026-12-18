import VerifiedTalmud.Catalog
/-! 91a:15. In the objection, a formal decision presupposes disagreement, which here would require some meaningful alternative for the woman. Under Rav Sheshet’s premises, her reliance on testimony leaves neither a dispute nor a need to decide one. This models his objection. -/
namespace Talmud.SheshetQuestionsTheNeedForARuling
open Catalog

def words : List String := ["א\"ר", "ששת", "אמינא", "כי", "ניים", "ושכיב", "רב", "אמרה", "להא", "שמעתתא", "הלכה", "מכלל", "דפליגי", "מאי", "הוה", "לה", "למיעבד", "מיאנס", "אנסה"]

abbrev consistent1377 (ruling contested choice : Bool) := (!ruling || contested) && (!contested || choice)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 1 = ["ששת"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["הלכה", "מכלל", "דפליגי"]) ∧
    (consistent1377 true d c = true ↔ d = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 6 = ["מאי", "הוה", "לה", "למיעבד", "מיאנס", "אנסה"]) ∧
    (consistent1377 r d false = true ↔ r = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.SheshetQuestionsTheNeedForARuling
