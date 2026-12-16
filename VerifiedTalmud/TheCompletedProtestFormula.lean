import VerifiedTalmud.Catalog
/-! 39a:1. The final words of 38b identify possession of the land as wrongful. The continuation announces a future court claim. Compare only the complete example with the earlier bare accusation. The model records completion of the quoted formula without ruling on intermediate formulations. -/
namespace Talmud.TheCompletedProtestFormula
open Catalog

def words : List String := ["ולמחר", "תבענא", "ליה", "בדינא", "הויא", "מחאה"]

abbrev example480 (specific lawsuit : Bool) := specific && lawsuit

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולמחר", "תבענא", "ליה", "בדינא"]) ∧
    (words.take 4 = ["ולמחר","תבענא","ליה","בדינא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["הויא", "מחאה"]) ∧
    (example480 true true = true ∧ example480 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCompletedProtestFormula
