import VerifiedTalmud.Catalog
/-! 139a:8. Model only the completed expenditure in Rava’s case. No new offset is charged against the assigned portion. Compare a hypothetical deduction with natural subtraction capped at the whole share. -/
namespace Talmud.RavasEldestBrotherAndTheClothingCharge
open Catalog

def words : List String := ["גמ׳", "אמר", "רבא", "האי", "גדול", "אחי", "דלבש", "ואיכסי", "מביתא", "מאי", "דעבד", "עבד"]

abbrev retained (portion _expense : Nat) := portion

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (n a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["גדול", "אחי", "דלבש", "ואיכסי", "מביתא"] ∧
     (words.drop 9).take 3 = ["מאי", "דעבד", "עבד"]) ∧
    (retained n a = retained n b) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n a : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["מאי", "דעבד", "עבד"]) ∧
    (retained n a ≠ n - a ↔ 0 < n ∧ 0 < a) := by
  refine ⟨by decide, ?_⟩
  unfold retained; omega

end Talmud.RavasEldestBrotherAndTheClothingCharge
