import VerifiedTalmud.Catalog
/-! 26a:4. Measure depth from the exterior. Exclude the midpoint, where this fragment does not settle a tie. Restrict to rags and metal strips without directional clues. Both locations are in the wall. -/
namespace Talmud.UndirectedObjectsInTheWall
open Catalog

def words : List String := ["ואלא", "מתני'", "דקתני", "מחציו", "ולחוץ", "שלו", "מחציו", "ולפנים", "של", "בעל", "הבית", "ולחזי", "אי", "קתא", "לגאו", "אי", "קתא", "לבר", "אי", "שנציה", "לגאו", "אי", "שנציה", "לבר", "מתני'", "באודרא", "ונסכא"]

abbrev finder (depth width : Nat) := 2 * depth < width

theorem textualCase (x w : Nat) :
    ((words.drop 3).take 8 = ["מחציו", "ולחוץ", "שלו", "מחציו", "ולפנים", "של", "בעל", "הבית"]) ∧
    (x ≤ w → 2*x ≠ w → (finder (w-x) w ↔ ¬ finder x w)) := by
  refine ⟨by decide, ?_⟩
  unfold finder
  omega

theorem consequence (x y w : Nat) :
    ((words.drop 11).take 7 = ["ולחזי", "אי", "קתא", "לגאו", "אי", "קתא", "לבר"] ∧
     (words.drop 25).take 2 = ["באודרא", "ונסכא"]) ∧
    (x ≤ y → y ≤ w → finder y w → finder x w) := by
  refine ⟨by decide, ?_⟩
  unfold finder
  omega

end Talmud.UndirectedObjectsInTheWall
