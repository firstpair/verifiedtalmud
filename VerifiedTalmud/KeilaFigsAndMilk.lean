import VerifiedTalmud.Catalog
/-! 70b:17. Figs, honey, milk. The Temple. -/
namespace Talmud.KeilaFigsAndMilk
open Catalog

def words : List String := ["דתניא", "אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב", "ונכנס", "למקדש"]

abbrev entered4742 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב"]) ∧
    (entered4742 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["ונכנס", "למקדש"]) ∧
    (entered4742 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeilaFigsAndMilk
