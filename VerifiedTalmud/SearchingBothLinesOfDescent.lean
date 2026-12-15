import VerifiedTalmud.Catalog
/-! 115a:9–10. Flags for issue include descendants through either sex. The branch number expresses priority, without assigning shares. Three denotes proceeding beyond the daughter’s branch. -/
namespace Talmud.SearchingBothLinesOfDescent
open Catalog

def paragraph9 : List String := ["גמ׳", "תנו", "רבנן", "בן", "אין", "לי", "אלא", "בן", "בן", "הבן", "או", "בת", "הבן", "או", "בן", "בת", "הבן", "מנין", "תלמוד", "לומר", "אין", "לו", "עיין", "עליו"]
def paragraph10 : List String := ["בת", "אין", "לי", "אלא", "בת", "בת", "הבת", "ובן", "הבת", "ובת", "בן", "הבת", "מנין", "ת\"ל", "אין", "לו", "עיין", "עליו"]

def words : List String := paragraph9 ++ paragraph10
abbrev nextBranch (son sonIssue daughter daughterIssue : Bool) : Nat := if son || sonIssue then 1 else if daughter || daughterIssue then 2 else 3

theorem textualCase (d i : Bool) :
    ((words.drop 8).take 16 = ["בן", "הבן", "או", "בת", "הבן", "או", "בן", "בת", "הבן", "מנין", "תלמוד", "לומר", "אין", "לו", "עיין", "עליו"]) ∧
    (nextBranch false true d i = 1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence (s d : Bool) :
    ((words.drop 29).take 13 = ["בת", "הבת", "ובן", "הבת", "ובת", "בן", "הבת", "מנין", "ת\"ל", "אין", "לו", "עיין", "עליו"]) ∧
    (nextBranch false s false d = 3 ↔ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.SearchingBothLinesOfDescent
