import VerifiedTalmud.Catalog
/-! 96a:24. Rami bar Ḥama. A husband in his wife’s property. -/
namespace Talmud.HusbandInWifesProperty
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "בעל", "בנכסי", "אשתו"]

abbrev asked3778 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) ∧
    (asked3778 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 3 = ["בעל", "בנכסי", "אשתו"]) ∧
    (asked3778 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandInWifesProperty
