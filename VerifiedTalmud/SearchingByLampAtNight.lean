import VerifiedTalmud.Catalog
/-! 4a:7–8. Rav Naḥman bar Yitzḥak: people are at home then, and lamplight suits the search. The flags mark people at home and good light for the search. He should not begin his regular study on the evening that ends the thirteenth and begins the fourteenth, lest he be drawn in and miss the search. The flags mark that evening and a scholar. -/
namespace Talmud.SearchingByLampAtNight
open Catalog

def paragraph7 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "בשעה", "שבני", "אדם", "מצויין", "בבתיהם", "ואור", "הנר", "יפה", "לבדיקה"]
def paragraph8 : List String := ["אמר", "אביי", "הילכך", "האי", "צורבא", "מרבנן", "לא", "לפתח", "בעידניה", "באורתא", "דתליסר", "דנגהי", "ארבסר", "דלמא", "משכא", "ליה", "שמעתיה", "ואתי", "לאימנועי", "ממצוה"]

def words : List String := paragraph7 ++ paragraph8
abbrev searchNow (peopleHome goodLight : Bool) := peopleHome && goodLight
abbrev mayStartStudy (eveOfFourteenth scholar : Bool) := !(eveOfFourteenth && scholar)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «abaye» then decide ((words.drop 14).take 3 = ["אמר", "אביי", "הילכך"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 5 = ["בשעה", "שבני", "אדם", "מצויין", "בבתיהם"]) ∧
    (searchNow true l = l ∧ searchNow false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 7 = ["לא", "לפתח", "בעידניה", "באורתא", "דתליסר", "דנגהי", "ארבסר"]) ∧
    (mayStartStudy true s = !s ∧ mayStartStudy false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SearchingByLampAtNight
