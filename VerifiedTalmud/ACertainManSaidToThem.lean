import VerifiedTalmud.Catalog
/-! 54a:23. A certain man; the flag says whether he instructed his heirs. He spoke to his heirs. -/
namespace Talmud.ACertainManSaidToThem
open Catalog

def words : List String := ["ההוא", "דאמר", "להו"]

abbrev bequest2527 (spoken : Bool) : Bool := spoken

theorem textualCase  :
    ((words.drop 0).take 1 = ["ההוא"]) ∧
    (bequest2527 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["דאמר", "להו"]) ∧
    (bequest2527 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ACertainManSaidToThem
