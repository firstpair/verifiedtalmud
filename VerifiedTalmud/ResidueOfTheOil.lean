import VerifiedTalmud.Catalog
/-! 40b:12. The flag says whether it is the buyer. Your residue, what shall I do with it? -/
namespace Talmud.ResidueOfTheOil
open Catalog

def words : List String := ["תנא", "אחד", "הלוקח", "ואחד", "המפקיד", "לפקטים", "מאי", "לפקטים", "אילימא", "כי", "היכי", "דלוקח", "לא", "מקבל", "פקטים", "מפקיד", "נמי", "לא", "מקבל", "פקטים", "ולימא", "ליה", "פקטך", "מאי", "איעביד", "להו"]

abbrev accepts2729 (buyer : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 1).take 5 = ["אחד", "הלוקח", "ואחד", "המפקיד", "לפקטים"]) ∧
    (accepts2729 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["ולימא", "ליה", "פקטך", "מאי", "איעביד", "להו"]) ∧
    (accepts2729 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidueOfTheOil
