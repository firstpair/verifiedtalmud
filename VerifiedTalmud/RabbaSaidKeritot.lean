import VerifiedTalmud.Catalog
/-! 16a:20. Yes. Rabba. -/
namespace Talmud.RabbaSaidKeritot
open Catalog

def words : List String := ["אמר", "רבה"]

abbrev said5158 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (said5158 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 1 = ["רבה"]) ∧
    (said5158 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaSaidKeritot
