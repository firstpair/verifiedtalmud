import VerifiedTalmud.Catalog
/-! 11b:8. In the preceding case the seller began distributing the batch for the festival. Yehuda allows completion afterward. Count only the unsold remainder. Subtract the sales made during the festival and the remaining authorized sales. Nothing from a new batch enters this accounting. -/
namespace Talmud.FinishingTheFestivalBatchUnderYehuda
open Catalog

def words : List String := ["ואליבא", "דרבי", "יהודה", "דאמר", "יגמור"]

abbrev balance123 (batch sold : Nat) := batch - sold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (s b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["ואליבא", "דרבי", "יהודה", "דאמר", "יגמור"]) ∧
    (s ≤ b → s + balance123 b s = b) := by
  refine ⟨by decide, ?_⟩
  unfold balance123
  omega

theorem consequence (s b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 2 = ["דאמר", "יגמור"]) ∧
    (balance123 b (s + balance123 b s) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold balance123
  omega

end Talmud.FinishingTheFestivalBatchUnderYehuda
