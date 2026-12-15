import VerifiedTalmud.Catalog
/-! 37a:15. The first flag marks Rabbi Yehuda’s report, the second a food from the seven species. In his report anything from the seven species gets the threefold blessing. The first flag marks the report Rabbi Yehuda gives in another’s name. A food outside the seven species does not get it on either reading. -/
namespace Talmud.SevenSpeciesInHisName
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "משמו", "כל", "שהוא", "משבעת", "המינים"]

abbrev threeBlessings (yehudaView fromSeven : Bool) : Bool := yehudaView && fromSeven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["כל", "שהוא", "משבעת", "המינים"]) ∧
    (threeBlessings true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "משמו"]) ∧
    (threeBlessings y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SevenSpeciesInHisName
