import VerifiedTalmud.Catalog
/-! 140b:1. One may slide the item off the reed, but not move the reed off it, since a reed is not a vessel. The flags mark removing the item and that the support is a vessel. If it hangs on a weaver’s vessel, moving the vessel is permitted too. -/
namespace Talmud.WeaversVesselMayBeMoved
open Catalog

def words : List String := ["משלפו", "לדידה", "מקניא", "שרי", "קניא", "ממנה", "אסור", "אמר", "רבא", "ואם", "כלי", "קיואי", "הוא", "מותר"]

abbrev mayMove (removingItem reedIsVessel : Bool) : Bool := removingItem || reedIsVessel
abbrev ruler : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["משלפו", "לדידה", "מקניא", "שרי"]) ∧
    (mayMove true v = true ∧ mayMove false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["ואם", "כלי", "קיואי", "הוא", "מותר"]) ∧
    (ruler = «rava» ∧ mayMove false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeaversVesselMayBeMoved
