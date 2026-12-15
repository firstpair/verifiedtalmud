import VerifiedTalmud.Catalog
/-! 5b:10–11. The first flag marks that marriage would bring her into a second house, the second that Rav Yosef’s reading is applied. The verse says she may go to another man so that his house is not destroyed, so on Rav Yosef’s reading she may not enter the yavam’s house. If so, she should not marry another man either, since his house too would be a second house; the function gives the same answer for every second house. -/
namespace Talmud.ThatHisHouseNotBeDestroyed
open Catalog

def paragraph10 : List String := ["ואית", "דאמרי", "אמר", "רב", "יוסף", "רחמנא", "אמר", "ויצאה", "מביתו", "והלכה", "והיתה", "לאיש", "אחר", "דלא", "ליסתריה", "לביתיה", "ואת", "אמרת", "תתייבם", "נמי", "יבומי"]
def paragraph11 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "לאחר", "לא", "תינשא", "דלא", "תיסתריה", "לביתיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayMarry (secondHouse yosefReading : Bool) : Bool := !(secondHouse && yosefReading)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 21).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["דלא", "ליסתריה", "לביתיה"]) ∧
    (mayMarry true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 5 = ["אלא", "מעתה", "לאחר", "לא", "תינשא"]) ∧
    (mayMarry s true = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThatHisHouseNotBeDestroyed
