import VerifiedTalmud.Catalog
/-! 103a:11. The assigned paragraph ends at the attribution. Record the questioner and absence of an answer here. An unanswered question differs from both possible Boolean resolutions. -/
namespace Talmud.YirmeyahsOpenQuestionMarker
open Catalog

def words : List String := ["בעי", "רבי", "ירמיה"]

abbrev question : Person × Option Bool := («rabbi-yirmeyah», none)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 3 = ["בעי", "רבי", "ירמיה"]) ∧
    (question.1 = «rabbi-yirmeyah» ∧ question.2 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 1 = ["בעי"]) ∧
    (question.2 ≠ some a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YirmeyahsOpenQuestionMarker
