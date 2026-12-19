import VerifiedTalmud.Catalog
/-! 133b:11. Karet. The circumciser. -/
namespace Talmud.ShredsOfCircumcisionKaret
open Catalog

def words : List String := ["ת\"ר", "מהלקטין", "את", "המילה", "ואם", "לא", "הילקט", "ענוש", "כרת", "מני", "א\"ר", "כהנא", "אומן"]

abbrev karet4703 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["ואם", "לא", "הילקט", "ענוש", "כרת"]) ∧
    (karet4703 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["מני", "א\"ר", "כהנא", "אומן"]) ∧
    (karet4703 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShredsOfCircumcisionKaret
