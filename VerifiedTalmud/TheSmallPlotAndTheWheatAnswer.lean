import VerifiedTalmud.Catalog
/-! 27b:1–2. The reference to a plot of any size is applied to wheat. Use the surrounding sixteen-cubit tree requirement under discussion to test the rejected generalization. An explicit positive radius witnesses why any size is broader than the tree condition. The example concerns the scope of the inference. -/
namespace Talmud.TheSmallPlotAndTheWheatAnswer
open Catalog

def paragraph1 : List String := ["ונקנין", "עמה", "נכסים", "שאין", "להם", "אחריות", "הכא", "במאי", "עסקינן", "בחיטי"]
def paragraph2 : List String := ["דיקא", "נמי", "דקתני", "כל", "שהוא", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev treeTest (radius : Nat) := 16 ≤ radius
abbrev smallPlot (radius : Nat) := 0 < radius ∧ radius < 16

theorem textualCase (r : Nat) :
    ((words.drop 0).take 6 = ["ונקנין", "עמה", "נכסים", "שאין", "להם", "אחריות"] ∧
     (words.drop 6).take 4 = ["הכא", "במאי", "עסקינן", "בחיטי"]) ∧
    (smallPlot r → ¬ treeTest r) := by
  refine ⟨by decide, ?_⟩
  unfold smallPlot treeTest
  omega

theorem consequence  :
    ((words.drop 10).take 6 = ["דיקא", "נמי", "דקתני", "כל", "שהוא", "ש\"מ"]) ∧
    (∃ r, smallPlot r ∧ ¬ treeTest r) := by
  refine ⟨by decide, ?_⟩
  exact ⟨1, by decide⟩

end Talmud.TheSmallPlotAndTheWheatAnswer
