import VerifiedTalmud.Catalog
/-! 11b:6. An entrance ten handbreadths high with doorposts three handbreadths high at its foot, but nowhere four wide. The first flag marks Rabbi Meir’s view, the second an opening narrower than four. Rabbi Meir carves to complete; the Rabbis do not, so for them a narrow opening does not count. -/
namespace Talmud.CarvingAnEntranceToFourHandbreadths
open Catalog

def words : List String := ["לא", "נחלקו", "אלא", "בגבוהה", "י'", "ויש", "ברגלה", "ג'", "ואין", "ברחבה", "ד'", "ויש", "בה", "לחוק", "להשלימה", "לארבעה", "ר\"מ", "סבר", "חוקקין", "להשלים", "ורבנן", "סברי", "אין", "חוקקין", "להשלים"]

abbrev entranceQualifies (height doorpost : Nat) : Bool := decide (height ≥ 10 ∧ doorpost ≥ 3)
abbrev carveToComplete (meirView narrow : Bool) : Bool := meirView || !narrow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["ר\"מ", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 5 = ["בגבוהה", "י'", "ויש", "ברגלה", "ג'"]) ∧
    (entranceQualifies 10 3 = true ∧ entranceQualifies 9 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 9 = ["ר\"מ", "סבר", "חוקקין", "להשלים", "ורבנן", "סברי", "אין", "חוקקין", "להשלים"]) ∧
    (carveToComplete false n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CarvingAnEntranceToFourHandbreadths
