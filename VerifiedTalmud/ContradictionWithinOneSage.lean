import VerifiedTalmud.Catalog
/-! 29b:11. The first flag says the two statements are by the same sage, the second that they clash. The Gemara sets one statement of Rava against another of his. The Gemara also sets Rav Naḥman against himself; a contradiction needs the same sage and clashing statements. -/
namespace Talmud.ContradictionWithinOneSage
open Catalog

def words : List String := ["ורמי", "דרבא", "אדרבא", "ורמי", "דרב", "נחמן", "אדרב", "נחמן", "דההוא"]

abbrev raisesContradiction (sameSage statementsClash : Bool) : Bool := sameSage && statementsClash

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["דרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 3 = ["ורמי", "דרבא", "אדרבא"]) ∧
    (raisesContradiction true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 6 = ["ורמי", "דרב", "נחמן", "אדרב", "נחמן", "דההוא"]) ∧
    (raisesContradiction a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ContradictionWithinOneSage
