import VerifiedTalmud.Catalog
/-! 16b:13. The flags record separation of terumah, first tithe and poor tithe. Second tithe is omitted because the case concerns a year of poor tithe. All three separations are required. -/
namespace Talmud.PoorTitheUntithed
open Catalog

def words : List String := ["אכל", "טבל", "ומעשר", "ראשון", "כו':", "אמר", "רב", "אכל", "טבל", "של", "מעשר", "עני", "לוקה"]

abbrev untithed (terumah first poor : Bool) := !(terumah && first && poor)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["אכל", "טבל", "של", "מעשר", "עני", "לוקה"]) ∧
    (untithed true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t f p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אכל", "טבל", "ומעשר", "ראשון"]) ∧
    (untithed t f p = false ↔ t = true ∧ f = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> cases p <;> decide

end Talmud.PoorTitheUntithed
