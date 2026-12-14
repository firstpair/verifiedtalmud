import VerifiedTalmud.Catalog
/-! 125a:12. The first flag says the object is a shard, the second that the view is Rabbi Yehuda’s. For Rabbi Yehuda even the whole oven is not a vessel. If the whole oven is not a vessel for him, its shards certainly are not; shards fail on either side, so they cannot be the point of dispute. -/
namespace Talmud.OvenShardsAccordingToRabbiYehuda
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אשי", "אי", "הכי", "אדמיפלגי", "בשברי", "תנור", "ליפלגו", "בתנור", "גופה", "השתא", "תנור", "גופה", "לרבי", "יהודה", "לא", "הוי", "מנא", "שבריו", "מיבעיא"]

abbrev isVessel (shard rabbiYehuda : Bool) : Bool := !rabbiYehuda && !shard

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 7 = ["תנור", "גופה", "לרבי", "יהודה", "לא", "הוי", "מנא"]) ∧
    (isVessel false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 2 = ["שבריו", "מיבעיא"]) ∧
    (isVessel true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OvenShardsAccordingToRabbiYehuda
