import VerifiedTalmud.Catalog
/-! 41a:6–7. Master is the contested designation here since the second party holds a lien. Rav questions calling the second party an emancipator. Encode the respective challenges without deciding the dispute. -/
namespace Talmud.TheTwoDescriptionsOfTheCreditor
open Catalog

def paragraph6 : List String := ["עולא", "מ\"ט", "לא", "אמר", "כרב", "אמר", "לך", "שני", "רבו", "קרית", "ליה"]
def paragraph7 : List String := ["ורב", "מ\"ט", "לא", "אמר", "כעולא", "אמר", "לך", "שני", "משחרר", "קרית", "ליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev wordingProblem (ravReading masterTerm : Bool) := ravReading == masterTerm

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["כרב"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["שני", "רבו", "קרית", "ליה"]) ∧
    (wordingProblem true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["שני", "משחרר", "קרית", "ליה"]) ∧
    (wordingProblem true m ≠ wordingProblem false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheTwoDescriptionsOfTheCreditor
