import VerifiedTalmud.Catalog
/-! 4a:21–22. The first flag marks watering to eat them, the second watering to improve their growth. To eat them it is permitted; to improve them it is forbidden. The first flag marks drawing water with a bucket from a well, the second water that was already drawn and is only poured. The baraita’s permission covers only water already drawn, so drawing with a bucket is excessive labor. Plain Ravina is entered as ravina-(i). -/
namespace Talmud.DrawingWaterForVegetablesOnTheFestival
open Catalog

def paragraph21 : List String := ["תנו", "רבנן", "מדלין", "לירקות", "כדי", "לאוכלן", "ואם", "בשביל", "לייפותן", "אסור"]
def paragraph22 : List String := ["רבינא", "ורבה", "תוספאה", "הוו", "קא", "אזלי", "באורחא", "חזו", "לההוא", "גברא", "דהוה", "דלי", "דוולא", "בחולא", "דמועדא", "אמר", "ליה", "רבה", "תוספאה", "לרבינא", "ליתי", "מר", "לשמתיה", "א\"ל", "והתניא", "מדלין", "לירקות", "כדי", "לאוכלן", "א\"ל", "מי", "סברת", "מאי", "מדלין", "מדלין", "מיא", "מאי"]

def words : List String := paragraph21 ++ paragraph22
abbrev mayIrrigate (toEat toImprove : Bool) : Bool := toEat && !toImprove
abbrev wouldBan (drawsWithBucket alreadyDrawn : Bool) : Bool := drawsWithBucket && !alreadyDrawn

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 10).take 1 = ["רבינא"]) else
  if p = «rabbah-tosafaah» then decide ((words.drop 27).take 2 = ["רבה", "תוספאה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbah-tosafaah» = true ∧
     (words.drop 6).take 4 = ["ואם", "בשביל", "לייפותן", "אסור"]) ∧
    (mayIrrigate true false = true ∧ mayIrrigate e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbah-tosafaah» = true ∧
     (words.drop 30).take 3 = ["ליתי", "מר", "לשמתיה"]) ∧
    (wouldBan true d = !d ∧ wouldBan false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DrawingWaterForVegetablesOnTheFestival
