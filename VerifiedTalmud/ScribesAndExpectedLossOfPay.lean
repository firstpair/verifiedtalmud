import VerifiedTalmud.Catalog
/-! 55a:1. Separate payment for the names from the remaining wages. Model the possible mistake as expecting to lose only the first part. Assume he anticipates the full loss. This measures the cost of the admission without deducing truth from that cost alone. -/
namespace Talmud.ScribesAndExpectedLossOfPay
open Catalog

def words : List String := ["ומאי", "שנא", "מדרבי", "אמי", "התם", "איכא", "למימר", "טעי", "בדר'", "ירמיה", "הכא", "כיון", "דקא", "מפסיד", "כוליה", "אגריה", "ואתא", "ואמר", "אימור", "קושטא", "קאמר:"]

abbrev expectedLoss (mistaken : Bool) (names rest : Nat) := if mistaken then names else names + rest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["מדרבי", "אמי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 8).take 2 = ["בדר'", "ירמיה"]) else
  false

theorem textualCase (n r : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 10 = ["ומאי", "שנא", "מדרבי", "אמי", "התם", "איכא", "למימר", "טעי", "בדר'", "ירמיה"]) ∧
    (expectedLoss true n r < expectedLoss false n r ↔ 0 < r) := by
  refine ⟨by decide, ?_⟩
  simp [expectedLoss]

theorem consequence (n r : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 11 = ["הכא", "כיון", "דקא", "מפסיד", "כוליה", "אגריה", "ואתא", "ואמר", "אימור", "קושטא", "קאמר:"]) ∧
    (n + r - expectedLoss false n r = 0) := by
  refine ⟨by decide, ?_⟩
  simp [expectedLoss]

end Talmud.ScribesAndExpectedLossOfPay
