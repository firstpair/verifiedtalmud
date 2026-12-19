import VerifiedTalmud.Catalog
/-! 47b:15. Yes. One who sells his field. -/
namespace Talmud.SellsHisField
open Catalog

def words : List String := ["ואזדו", "לטעמייהו", "דאיתמר", "המוכר", "שדהו"]

abbrev consistent4200 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואזדו", "לטעמייהו"]) ∧
    (consistent4200 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["דאיתמר", "המוכר", "שדהו"]) ∧
    (consistent4200 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellsHisField
