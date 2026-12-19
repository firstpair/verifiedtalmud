import VerifiedTalmud.Catalog
/-! 47b:18. Asked. Others’ too. -/
namespace Talmud.AcceptedGuarding
open Catalog

def words : List String := ["איבעיא", "להו", "היכא", "דקביל", "עליה", "נטירותא", "מהו", "דנפשיה", "הוא", "דקביל", "עליה", "או", "דלמא", "אפילו", "נטירותא", "דעלמא", "קביל", "עליה"]

abbrev asked5066 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["היכא", "דקביל", "עליה", "נטירותא", "מהו"]) ∧
    (asked5066 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["או", "דלמא", "אפילו", "נטירותא", "דעלמא", "קביל", "עליה"]) ∧
    (asked5066 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcceptedGuarding
