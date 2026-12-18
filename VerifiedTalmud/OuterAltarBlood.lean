import VerifiedTalmud.Catalog
/-! 16a:12. The flag says whether the blood is for the outer altar. A proof. -/
namespace Talmud.OuterAltarBlood
open Catalog

def words : List String := ["ת\"ש", "בד\"א", "בדמים", "הניתנין", "על", "מזבח", "החיצון"]

abbrev firstPlacement3009 (outer : Bool) : Bool := outer

theorem textualCase  :
    ((words.drop 1).take 6 = ["בד\"א", "בדמים", "הניתנין", "על", "מזבח", "החיצון"]) ∧
    (firstPlacement3009 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ת\"ש"]) ∧
    (firstPlacement3009 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterAltarBlood
