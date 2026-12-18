import VerifiedTalmud.Catalog
/-! 13a:13. Whom Rabbi Meir served first. Who prohibited the vitriol; two difficulties in all. -/
namespace Talmud.TwoDifficultiesOnRabbiMeir
open Catalog

def words : List String := ["קשיא", "שימוש", "אשימוש", "קשיא", "אסרה", "אאסרה"]

abbrev difficulties2463 : List String := ["service","prohibition"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["קשיא", "שימוש", "אשימוש"]) ∧
    (difficulties2463.head? = some "service") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["קשיא", "אסרה", "אאסרה"]) ∧
    (difficulties2463.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDifficultiesOnRabbiMeir
