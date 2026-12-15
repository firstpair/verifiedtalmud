import VerifiedTalmud.Catalog
/-! 88a:15–17. Measure in quarters of a log. Each use refers to the named vessel’s capacity. Compare one filling of each vessel independently of the total number of fillings needed. -/
namespace Talmud.ThreeVesselsInQuarterLogs
open Catalog

def paragraph15 : List String := ["מתני׳", "רביעית", "מה", "היתה", "משמשת", "רביעית", "מים", "למצורע", "ורביעית", "שמן", "לנזיר"]
def paragraph16 : List String := ["חצי", "לוג", "מה", "היה", "משמש", "חצי", "לוג", "מים", "לסוטה", "וחצי", "לוג", "שמן", "לתודה"]
def paragraph17 : List String := ["ובלוג", "היה", "מודד", "לכל", "המנחות"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
inductive UseCase where | purification | nazir | sota | thanks | meal deriving DecidableEq
def quarters : UseCase → Nat
  | .purification | .nazir => 1
  | .sota | .thanks => 2
  | .meal => 4

theorem textualCase  :
    ((words.drop 5).take 6 = ["רביעית", "מים", "למצורע", "ורביעית", "שמן", "לנזיר"] ∧
     (words.drop 16).take 8 = ["חצי", "לוג", "מים", "לסוטה", "וחצי", "לוג", "שמן", "לתודה"]) ∧
    (quarters .purification = quarters .nazir ∧ quarters .sota = quarters .thanks ∧ quarters .sota = 2 * quarters .purification) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : UseCase) :
    ((words.drop 24).take 5 = ["ובלוג", "היה", "מודד", "לכל", "המנחות"]) ∧
    (quarters .purification + quarters .sota < quarters u ↔ u = .meal) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ThreeVesselsInQuarterLogs
