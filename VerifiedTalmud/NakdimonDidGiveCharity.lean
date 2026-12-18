import VerifiedTalmud.Catalog
/-! 66b:14. The flag says whether he gave for his own honor. Woolen garments were spread before him. -/
namespace Talmud.NakdimonDidGiveCharity
open Catalog

def words : List String := ["ונקדימון", "בן", "גוריון", "לא", "עבד", "צדקה", "והתניא", "אמרו", "עליו", "על", "נקדימון", "בן", "גוריון", "כשהיה", "יוצא", "מביתו", "לבית", "המדרש", "כלי", "מילת", "היו"]

abbrev charity2675 (forHonor : Bool) : Bool := !forHonor

def inPassage (p : Person) : Bool :=
  if p = «nakdimon» then decide ((words.drop 0).take 3 = ["ונקדימון", "בן", "גוריון"]) else
  false

theorem textualCase  :
    (inPassage «nakdimon» = true ∧
     (words.drop 0).take 6 = ["ונקדימון", "בן", "גוריון", "לא", "עבד", "צדקה"]) ∧
    (charity2675 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nakdimon» = true ∧
     (words.drop 18).take 3 = ["כלי", "מילת", "היו"]) ∧
    (charity2675 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NakdimonDidGiveCharity
