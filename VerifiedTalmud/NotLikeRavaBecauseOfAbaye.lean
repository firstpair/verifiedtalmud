import VerifiedTalmud.Catalog
/-! 2b:4. A source stated but open to a difficulty is not adopted. The flags mark that the source was stated and that a difficulty stands against it. The difficulty raised against Rava’s derivation is Abaye’s. -/
namespace Talmud.NotLikeRavaBecauseOfAbaye
open Catalog

def words : List String := ["כרבא", "נמי", "לא", "אמרי", "משום", "קושיא", "דאביי"]

abbrev sourceAccepted (stated difficulty : Bool) : Bool := stated && !difficulty
abbrev objector (p : Person) : Person := if p = «rava» then «abaye» else p

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["כרבא"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["כרבא", "נמי", "לא", "אמרי"]) ∧
    (sourceAccepted true true = false ∧ sourceAccepted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 3 = ["משום", "קושיא", "דאביי"]) ∧
    (objector «rava» = «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotLikeRavaBecauseOfAbaye
