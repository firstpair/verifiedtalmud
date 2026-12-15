import VerifiedTalmud.Catalog
/-! 15a:2. Use a panel of three as in the aligned explanation. The goods must be designated for the valuation obligation. The corrected wording makes the goods the subject of appraisal. Count the specified panel exactly. -/
namespace Talmud.MovablesPledgedForValuations
open Catalog

def words : List String := ["רב", "חסדא", "אמר", "אבימי", "במתפיס", "מטלטלין", "לערכין", "האי", "ערכין", "המטלטלין", "מטלטלין", "של", "ערכין", "מיבעי", "ליה", "תני", "מטלטלין", "של", "ערכין"]

abbrev appraisal (movable pledged : Bool) (experts : Nat) := movable = true ∧ pledged = true ∧ experts = 3

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «avimi» then decide ((words.drop 2).take 2 = ["אמר", "אבימי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 4).take 3 = ["במתפיס", "מטלטלין", "לערכין"]) ∧
    (appraisal true p 3 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n m : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 15).take 4 = ["תני", "מטלטלין", "של", "ערכין"]) ∧
    (n ≤ 3 → (appraisal true true (n + m) ↔ m = 3 - n)) := by
  refine ⟨by decide, ?_⟩
  simp [appraisal]; omega

end Talmud.MovablesPledgedForValuations
