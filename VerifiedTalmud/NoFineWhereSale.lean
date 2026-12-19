import VerifiedTalmud.Catalog
/-! 26b:4. The flag says whether there is sale. No sale. -/
namespace Talmud.NoFineWhereSale
open Catalog

def words : List String := ["מתני׳", "כל", "מקום", "שיש", "מכר", "אין", "קנס", "וכל", "מקום", "שיש", "קנס", "אין", "מכר:"]

abbrev fine3742 (sale : Bool) : Bool := !sale

theorem textualCase  :
    ((words.drop 1).take 6 = ["כל", "מקום", "שיש", "מכר", "אין", "קנס"]) ∧
    (fine3742 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["וכל", "מקום", "שיש", "קנס", "אין", "מכר:"]) ∧
    (fine3742 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFineWhereSale
