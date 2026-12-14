import VerifiedTalmud.Catalog
/-! 12a:14–15. The first flag marks wine and the second the ruling in accordance with Rabbi Yosei. Rav Yitzḥak bar Abba is not identified. Rav Naḥman bar Yitzḥak limits Rabbi Yosei’s statement to wine. -/
namespace Talmud.BeerBarrelOnTheIntermediateDays
open Catalog

def paragraph14 : List String := ["אמר", "רב", "יצחק", "בר", "אבא", "מאן", "תנא", "שינוי", "במועד", "בדבר", "האבד", "דלא", "כר'", "יוסי", "אמר", "רב", "יוסף", "הלכה", "כר'", "יוסי"]
def paragraph15 : List String := ["בעו", "מיניה", "מרב", "נחמן", "בר", "יצחק", "מהו", "למישע", "חביתא", "דשיכרא", "בחולא", "דמועדא", "אמר", "להו", "סיני", "אמר", "הלכה", "כר'", "יוסי", "אימור", "דאמר", "רבי", "יוסי", "בחמרא", "בשיכרא", "מי", "אמר"]

def words : List String := paragraph14 ++ paragraph15
abbrev permitted (wine yoseRule : Bool) := wine && yoseRule

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 2 = ["רב", "יוסף"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 23).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 41).take 3 = ["רבי", "יוסי", "בחמרא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 4 = ["אמר", "רב", "יוסף", "הלכה"]) ∧
    (permitted true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 44).take 3 = ["בשיכרא", "מי", "אמר"]) ∧
    (permitted false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BeerBarrelOnTheIntermediateDays
