import VerifiedTalmud.Catalog
/-! 41b:10. Reish Lakish defines the outer chamber by visibility in the specified seated posture. This is the proposal preceding Rabbi Yoḥanan’s objection. For a location admitted by the broader test, the two results diverge exactly when flow reaches a point excluded by visibility. -/
namespace Talmud.VisibilityAndTheOuterChamber
open Catalog

def words : List String := ["כל", "הנשים", "מטמאין", "בבית", "החיצון", "הי", "ניהו", "בית", "החיצון", "אמר", "ריש", "לקיש", "כל", "שתינוקת", "יושבת", "ונראת"]

abbrev reached758 (flow visible : Bool) := flow && visible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["כל", "הנשים", "מטמאין", "בבית", "החיצון"]) ∧
    (reached758 true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (f v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 7 = ["אמר", "ריש", "לקיש", "כל", "שתינוקת", "יושבת", "ונראת"]) ∧
    (reached758 f v ≠ reached758 f true ↔ f = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> decide

end Talmud.VisibilityAndTheOuterChamber
