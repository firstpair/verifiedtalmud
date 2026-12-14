import VerifiedTalmud.Catalog
/-! 7b:12–13. The flags mark Rabbi Yoshiya’s view and sunlight that enters through the walls. For him that sunlight also counts against the sukka; for the Rabbis only the roofing matters. Height is counted in cubits and the flag marks Rabbi Yehuda’s view. The Rabbis disqualify a sukka above twenty cubits; Rabbi Yehuda validates it. -/
namespace Talmud.SukkaAboveTwentyCubitsAndSunFromTheWalls
open Catalog

def paragraph12 : List String := ["רבי", "יאשיה", "הא", "דאמרן"]
def paragraph13 : List String := ["רבי", "יהודה", "דתנן", "סוכה", "שהיא", "גבוהה", "למעלה", "מכ'", "אמה", "פסולה", "רבי", "יהודה", "מכשיר"]

def words : List String := paragraph12 ++ paragraph13
abbrev sunCounts (yoshiyaView fromWalls : Bool) := !fromWalls || yoshiyaView
abbrev fitSukka (height : Nat) (yehudaView : Bool) : Bool := yehudaView || height ≤ 20

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 0).take 2 = ["רבי", "יאשיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["רבי", "יהודה", "דתנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רבי", "יאשיה", "הא", "דאמרן"]) ∧
    (sunCounts true true = true ∧ sunCounts false true = false ∧ sunCounts y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 10 = ["סוכה", "שהיא", "גבוהה", "למעלה", "מכ'", "אמה", "פסולה", "רבי", "יהודה", "מכשיר"]) ∧
    (fitSukka 21 false = false ∧ fitSukka 21 true = true ∧ fitSukka 20 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkaAboveTwentyCubitsAndSunFromTheWalls
