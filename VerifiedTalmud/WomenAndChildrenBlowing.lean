import VerifiedTalmud.Catalog
/-! 33a:4–5. The flag marks urine; water and wine are allowed for polishing. The Mishnah follows Rabbi Yehuda; the baraita follows Rabbi Yosei and Rabbi Shimon. Children are prevented under neither. -/
namespace Talmud.WomenAndChildrenBlowing
open Catalog

def paragraph4 : List String := ["מתני'", "מני", "אבא", "שאול", "היא", "דתניא", "אבא", "שאול", "אומר", "מים", "או", "יין", "מותר", "כדי", "לצחצחו", "מי", "רגלים", "אסור", "מפני", "הכבוד:"]
def paragraph5 : List String := ["אין", "מעכבין", "את", "התינוקות", "מלתקוע:", "הא", "נשים", "מעכבין", "והתניא", "אין", "מעכבין", "לא", "את", "הנשים", "ולא", "את", "התינוקות", "מלתקוע", "ביום", "טוב", "אמר", "אביי", "ל\"ק", "הא", "רבי", "יהודה", "הא", "רבי", "יוסי", "ורבי", "שמעון"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayPour (urine : Bool) := !urine
abbrev prevented (woman followsYehuda : Bool) := woman && followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 6).take 3 = ["אבא", "שאול", "אומר"]) else
  if p = «abaye» then decide ((words.drop 38).take 4 = ["ביום", "טוב", "אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 3 = ["הא", "רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 46).take 3 = ["הא", "רבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 49).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 4 = ["מי", "רגלים", "אסור", "מפני"]) ∧
    (mayPour u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (y : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 9 = ["אין", "מעכבין", "לא", "את", "הנשים", "ולא", "את", "התינוקות", "מלתקוע"]) ∧
    (prevented true y = false ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WomenAndChildrenBlowing
