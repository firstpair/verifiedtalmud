import VerifiedTalmud.Catalog
/-! 25a:27. The flag says whether water is used. Water is too strong. -/
namespace Talmud.NotExaminedInWater
open Catalog

def words : List String := ["ואין", "בודקין", "אותו", "במים", "שהמים", "עזין"]

abbrev examineIn2545 (water : Bool) : Bool := !water

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואין", "בודקין", "אותו", "במים"]) ∧
    (examineIn2545 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["שהמים", "עזין"]) ∧
    (examineIn2545 true = false ∧ examineIn2545 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotExaminedInWater
