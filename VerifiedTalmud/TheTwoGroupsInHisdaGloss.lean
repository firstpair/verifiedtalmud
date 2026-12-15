import VerifiedTalmud.Catalog
/-! 36b:14. The aligned reading renders pros as an ordinance. The list preserves the order of the three components in the explanation. Bulei and butei are the two coordinated terms. This paragraph leaves their further explanation for later. -/
namespace Talmud.TheTwoGroupsInHisdaGloss
open Catalog

def words : List String := ["מאי", "פרוסבול", "אמר", "רב", "חסדא", "פרוס", "בולי", "ובוטי"]

inductive Part where | pros | bulei | butei deriving DecidableEq
abbrev gloss := [Part.pros,.bulei,.butei]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["מאי", "פרוסבול", "אמר", "רב", "חסדא", "פרוס"]) ∧
    (gloss.head? = some .pros) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 3 = ["פרוס", "בולי", "ובוטי"]) ∧
    (gloss.drop 1 = [.bulei,.butei] ∧ (gloss.drop 1).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoGroupsInHisdaGloss
