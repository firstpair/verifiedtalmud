import VerifiedTalmud.Catalog
/-! 4a:5. Compare the wording after the certainty marker with that after the question formula. Some true records an assertion. None leaves the question about Rava open and does not record a negative answer. -/
namespace Talmud.DisputeOrOpenQuestionAboutCubits
open Catalog

def words : List String := ["לאביי", "ודאי", "תנאי", "היא", "לרבא", "מי", "לימא", "תנאי", "היא"]

abbrev statement (abaye : Bool) : Option Bool := if abaye then some true else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["לאביי", "ודאי", "תנאי", "היא", "לרבא", "מי", "לימא", "תנאי", "היא"]) ∧
    ((words.drop 2).take 2 = ["תנאי","היא"] ∧ words.drop 7 = ["תנאי","היא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["לאביי", "ודאי", "תנאי", "היא", "לרבא", "מי", "לימא", "תנאי", "היא"]) ∧
    (statement a = some true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DisputeOrOpenQuestionAboutCubits
