import VerifiedTalmud.Catalog
/-! 67a:16. The flag says whether the fetus is counted. It might block them. -/
namespace Talmud.TheFetusAlsoInherits
open Catalog

def words : List String := ["זכרים", "יאכלו", "והאיכא", "עובר", "קסבר"]

abbrev mayEat2796 (fetusCounted : Bool) : Bool := !fetusCounted

theorem textualCase  :
    ((words.drop 0).take 2 = ["זכרים", "יאכלו"]) ∧
    (mayEat2796 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["והאיכא", "עובר"]) ∧
    (mayEat2796 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFetusAlsoInherits
