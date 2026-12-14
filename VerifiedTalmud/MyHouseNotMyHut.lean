import VerifiedTalmud.Catalog
/-! 103a:12–13. The first flag marks the husband’s house, the second a mere hut. Rav Yosef taught that “you shall dwell in my house” gives her the house, not a hut. The first flag marks the widow’s living quarters, the second a sale. Rav Naḥman says orphans who sold her quarters did nothing. -/
namespace Talmud.MyHouseNotMyHut
open Catalog

def paragraph12 : List String := ["תני", "רב", "יוסף", "בביתי", "ולא", "בבקתי"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "יתומים", "שמכרו", "מדור", "אלמנה", "לא", "עשו", "ולא", "כלום"]

def words : List String := paragraph12 ++ paragraph13
abbrev dwellingDue (house hut : Bool) := house && !hut
abbrev saleStands (widowsQuarters _sold : Bool) := !widowsQuarters

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["תני", "רב", "יוסף"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (t h : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 3 = ["בביתי", "ולא", "בבקתי"]) ∧
    (dwellingDue true false = true ∧ dwellingDue t true = false ∧ dwellingDue false h = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 8 = ["יתומים", "שמכרו", "מדור", "אלמנה", "לא", "עשו", "ולא", "כלום"]) ∧
    (saleStands true s = false ∧ saleStands false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MyHouseNotMyHut
