import VerifiedTalmud.Catalog
/-! 10a:15–16. Rav Huna’s rebuke assumes the act is not permitted. He teaches that it is permitted. -/
namespace Talmud.MillstonesOnIntermediateDays
open Catalog

def paragraph15 : List String := ["רב", "הונא", "שמעיה", "לההוא", "גברא", "דקא", "מנקר", "ריחיא", "בחולא", "דמועדא", "אמר", "מאן", "האי", "איתחיל", "גופיה", "דקא", "מחיל", "חולא", "דמועדא", "סבר", "לה", "כיש", "אומרים"]
def paragraph16 : List String := ["דרש", "רב", "חמא", "נוקרין", "ריחים", "במועד", "משום", "רבי", "מאיר", "אמר", "אפילו", "סוס", "שרוכב", "עליו", "וחמור", "שרוכב", "עליו", "(ומותר)", "ליטול", "צפרנים", "בחולו", "של", "מועד"]

def words : List String := paragraph15 ++ paragraph16
abbrev desecrates (permitted : Bool) := !permitted

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  if p = «rav-hama» then decide ((words.drop 25).take 1 = ["חמא"]) else
  if p = «rabbi-meir» then decide ((words.drop 31).take 1 = ["מאיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-hama» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 4 = ["דקא", "מחיל", "חולא", "דמועדא"]) ∧
    (desecrates p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-hama» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 3 = ["נוקרין", "ריחים", "במועד"]) ∧
    (desecrates true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MillstonesOnIntermediateDays
