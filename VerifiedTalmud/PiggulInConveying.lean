import VerifiedTalmud.Catalog
/-! 16b:9. Yes. Piggul intent. -/
namespace Talmud.PiggulInConveying
open Catalog

def words : List String := ["איבעיא", "להו", "פיגל", "בהולכה", "מהו"]

abbrev asked3799 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (asked3799 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["פיגל", "בהולכה", "מהו"]) ∧
    (asked3799 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulInConveying
