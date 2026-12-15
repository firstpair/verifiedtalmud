import VerifiedTalmud.Catalog
/-! 33b:3. Count the spoon and its cover as two components held together in the final assignment. Compare the ordered assignments with one component per bearer. Only the last bearer has an additional component. -/
namespace Talmud.FiveBearersOnTheSteps
open Catalog

def words : List String := ["ב", "באו", "ועמדו", "על", "מעלות", "האולם", "עמדו", "הראשונים", "לדרום", "אחיהם", "הכהנים", "וחמשה", "כלים", "בידם", "הטני", "ביד", "אחד", "והכוז", "ביד", "אחד", "והמחתה", "ביד", "אחד", "והבזך", "ביד", "אחד", "וכף", "וכסויו", "ביד", "אחד"]

abbrev loads : List Nat := [1,1,1,1,2]
abbrev stations : List Nat := [1,1,1,1,1]

theorem textualCase  :
    ((words.drop 11).take 3 = ["וחמשה", "כלים", "בידם"] ∧
     (words.drop 14).take 16 = ["הטני", "ביד", "אחד", "והכוז", "ביד", "אחד", "והמחתה", "ביד", "אחד", "והבזך", "ביד", "אחד", "וכף", "וכסויו", "ביד", "אחד"]) ∧
    (loads.length = 5 ∧ loads.sum = 6 ∧ loads.getLast? = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["וכף", "וכסויו", "ביד", "אחד"]) ∧
    (loads.take 4 = stations.take 4 ∧ loads.sum = stations.sum + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveBearersOnTheSteps
