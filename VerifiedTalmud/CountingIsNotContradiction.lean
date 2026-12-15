import VerifiedTalmud.Catalog
/-! 20b:1. The first flag marks witnesses who only count, the second a difference between them. A difference in counting is not a contradiction. The first flag marks witnesses who merely count, the second a difference between them. If Rav divided testimony in the stringent case of two full sets of witnesses, the lenient case follows a fortiori; a discrepancy that is mere counting is not a contradiction. -/
namespace Talmud.CountingIsNotContradiction
open Catalog

def words : List String := ["הא", "למה", "לי", "השתא", "יש", "לומר", "חמירתא", "אמר", "רב", "קילתא", "לא", "אמר", "אמרי", "במערבא", "אין", "הכחשה", "במונה:"]

abbrev contradicted (mereCounting differ : Bool) : Bool := differ && !mereCounting

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["אמרי", "במערבא", "אין", "הכחשה"]) ∧
    (contradicted true d = false ∧ contradicted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 3).take 9 = ["השתא", "יש", "לומר", "חמירתא", "אמר", "רב", "קילתא", "לא", "אמר"]) ∧
    (contradicted true true = false ∧ contradicted false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingIsNotContradiction
