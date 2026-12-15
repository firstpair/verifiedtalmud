import VerifiedTalmud.Catalog
/-! 115a:17. The flags mark that he took the lower and the upper millstone as collateral. Rav Yehuda counts one set for each stone taken. One set for the lower stone and one for the upper stone add up to the two sets Rav Yehuda states. -/
namespace Talmud.MillstonePairTwoLashes
open Catalog

def words : List String := ["ורב", "יהודה", "אמר", "חבל", "ריחים", "לוקה", "אחת", "ורכב", "לוקה", "אחת", "ריחים", "ורכב", "לוקה", "שתים", "כי", "נפש", "הוא", "חובל"]

abbrev sets (lower upper : Bool) : Nat := (if lower then 1 else 0) + (if upper then 1 else 0)
abbrev total (lowerSets upperSets : Nat) : Nat := lowerSets + upperSets

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["ורב", "יהודה", "אמר"]) else
  false

theorem textualCase (l u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 7 = ["חבל", "ריחים", "לוקה", "אחת", "ורכב", "לוקה", "אחת"]) ∧
    (sets true true = 2 ∧ (sets l u = 1 ↔ l ≠ u)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (u : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 4 = ["ריחים", "ורכב", "לוקה", "שתים"]) ∧
    (total 1 u = 2 ↔ u = 1) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.MillstonePairTwoLashes
