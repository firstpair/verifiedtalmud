import VerifiedTalmud.Catalog
/-! 60a:1–2. The flag says whether she has seen blood. Like a menstruant. -/
namespace Talmud.GentileWhoSees
open Catalog

def paragraph1 : List String := ["הרואה"]
def paragraph2 : List String := ["ממאי", "דומיא", "דנדה", "מה", "נדה", "דקחזיא", "אף", "נכרית", "דקא", "חזיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev relevant3362 (sees : Bool) : Bool := sees

theorem textualCase  :
    ((words.drop 0).take 1 = ["הרואה"]) ∧
    (relevant3362 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["מה", "נדה", "דקחזיא", "אף", "נכרית", "דקא", "חזיא"]) ∧
    (relevant3362 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileWhoSees
