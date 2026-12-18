import VerifiedTalmud.Catalog
/-! 53b:5. The first tanna’s. He does not hold it. -/
namespace Talmud.AccordingToTheFirstTanna
open Catalog

def words : List String := ["לדבריו", "דתנא", "קמא", "קאמר", "וליה", "לא", "סבירא", "ליה"]

abbrev ownView3449 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["לדבריו", "דתנא", "קמא", "קאמר"]) ∧
    (ownView3449 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["וליה", "לא", "סבירא", "ליה"]) ∧
    (ownView3449 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccordingToTheFirstTanna
