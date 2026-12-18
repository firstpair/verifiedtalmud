import VerifiedTalmud.Catalog
/-! 70b:11. The flag says whether he ate it properly. He eats it as commanded and is not drawn. -/
namespace Talmud.SecondTitheInJerusalem
open Catalog

def words : List String := ["אכל", "מעשר", "שני", "בירושלים:", "כיון", "דכי", "אורחיה", "הוא", "קא", "אכיל", "ליה", "לא", "ממשיך:"]

abbrev rebellious2688 (proper : Bool) : Bool := !proper

theorem textualCase  :
    ((words.drop 0).take 4 = ["אכל", "מעשר", "שני", "בירושלים:"]) ∧
    (rebellious2688 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 9 = ["כיון", "דכי", "אורחיה", "הוא", "קא", "אכיל", "ליה", "לא", "ממשיך:"]) ∧
    (rebellious2688 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheInJerusalem
