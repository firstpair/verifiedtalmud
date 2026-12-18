import VerifiedTalmud.Catalog
/-! 85a:24. The flag says whether it teaches something else. It is needed for another lesson. -/
namespace Talmud.ThisVerseIsNeeded
open Catalog

def words : List String := ["האי", "מבעי", "ליה"]

abbrev needed2724 (otherLesson : Bool) : Bool := otherLesson

theorem textualCase  :
    ((words.drop 0).take 1 = ["האי"]) ∧
    (needed2724 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מבעי", "ליה"]) ∧
    (needed2724 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisVerseIsNeeded
