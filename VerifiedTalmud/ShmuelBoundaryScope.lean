import VerifiedTalmud.Catalog
/-! 95a:11. Represent the correction as limiting the earlier statement to eruv arrangements. Within this two-way classification a missing structural marker cannot be resolved by the corrected report simply by calling it an eruv issue. -/
namespace Talmud.ShmuelBoundaryScope
open Catalog

def words : List String := ["וא\"ל", "רב", "חנא", "בגדתאה", "לרב", "יהודה", "אמר", "שמואל", "אפילו", "במבוי", "שניטל", "קורתו", "או", "לחייו", "וא\"ל", "בעירובין", "אמרתי", "לך", "ולא", "במחיצות"]

inductive Domain where
 | eruv | partition
 deriving DecidableEq
def withinReport (d : Domain) := d = .eruv

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 4 = ["לרב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 15).take 5 = ["בעירובין", "אמרתי", "לך", "ולא", "במחיצות"]) ∧
    (withinReport .eruv ∧ ¬ withinReport .partition) := by
  refine ⟨by decide, ?_⟩
  unfold withinReport
  decide

theorem consequence (d : Domain) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["שניטל", "קורתו", "או", "לחייו"] ∧
     (words.drop 18).take 2 = ["ולא", "במחיצות"]) ∧
    (¬ withinReport d ↔ d = .partition) := by
  refine ⟨by decide, ?_⟩
  cases d <;> simp [withinReport]

end Talmud.ShmuelBoundaryScope
