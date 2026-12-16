import VerifiedTalmud.Catalog
/-! 65b:8. The same six words equating a party’s admission to a hundred witnesses appear after both comparative introductions. Model the answer’s ground for limiting the comparison. With admission fixed, imposing consequences on others prevents the direct transfer of the monetary rule. -/
namespace Talmud.TheAdmissionAndThirdPartyInterests
open Catalog

def words : List String := ["אי", "מה", "להלן", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי", "אף", "כאן", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי", "א\"ל", "התם", "לא", "קא", "חייב", "לאחריני", "הכא", "קא", "חייב", "לאחריני"]

abbrev admission175 (admitted affectsOthers : Bool) := admitted && !affectsOthers

theorem textualCase  :
    ((words.drop 1).take 16 = ["מה", "להלן", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי", "אף", "כאן", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי"]) ∧
    ((words.drop 3).take 6 = (words.drop 11).take 6 ∧ (words.filter (· == "כמאה")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 18).take 9 = ["התם", "לא", "קא", "חייב", "לאחריני", "הכא", "קא", "חייב", "לאחריני"]) ∧
    (admission175 true a ≠ admission175 true false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAdmissionAndThirdPartyInterests
