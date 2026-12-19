import VerifiedTalmud.Catalog
/-! 49b:7. Asked. Mere stringency. -/
namespace Talmud.MerelyStringency
open Catalog

def words : List String := ["ואידך", "ההוא", "חומרא", "בעלמא"]

abbrev stringency4463 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואידך"]) ∧
    (stringency4463 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["ההוא", "חומרא", "בעלמא"]) ∧
    (stringency4463 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MerelyStringency
