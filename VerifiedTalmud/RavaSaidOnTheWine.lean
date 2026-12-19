import VerifiedTalmud.Catalog
/-! 69a:13. Yes. Rava. -/
namespace Talmud.RavaSaidOnTheWine
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev speaker3536 : String := "Rava"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaker3536 = "Rava") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 1 = ["רבא"]) ∧
    (speaker3536 = "Rava") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaSaidOnTheWine
