import VerifiedTalmud.Catalog
/-! 31b:11–12. Rav Ḥanan bar Rava reports this in Rav’s name. The north wind is one of the four. Rava went; Rav Naḥman bar Yitzḥak did not. -/
namespace Talmud.FourWindsAndTheGoldenChair
open Catalog

def paragraph11 : List String := ["אמר", "להו", "הכי", "אמר", "רב", "חנן", "בר", "רבא", "אמר", "רב", "ד'", "רוחות", "מנשבות", "בכל", "יום", "ורוח", "צפונית", "מנשבת", "עם", "כולן", "שאלמלא", "כן", "אין", "העולם", "מתקיים", "אפילו", "שעה", "אחת", "ורוח", "דרומית", "קשה", "מכולן", "ואלמלא", "בן", "נץ", "מעמידה", "מחרבת", "כל", "העולם", "כולו", "מפניה", "שנאמר", "(איוב", "לט,", "כו)", "המבינתך", "יאבר", "נץ", "יפרש", "כנפיו", "לתימן"]
def paragraph12 : List String := ["רבא", "ורב", "נחמן", "בר", "יצחק", "הוו", "יתבי", "הוה", "חליף", "ואזיל", "רב", "נחמן", "בר", "יעקב", "דיתיב", "בגוהרקא", "דדהבא", "ופריס", "עליה", "סרבלא", "דכרתי", "רבא", "אזל", "לגביה", "רב", "נחמן", "בר", "יצחק", "לא", "אזל", "לגביה", "אמר", "דלמא", "מאינשי", "דבי", "ריש", "גלותא", "נינהו", "רבא", "צריך", "להו", "אנא", "לא", "צריכנא", "להו"]

def words : List String := paragraph11 ++ paragraph12
abbrev wentToGreet (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 5).take 3 = ["חנן", "בר", "רבא"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 53).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 62).take 3 = ["נחמן", "בר", "יעקב"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 9 = ["רוחות", "מנשבות", "בכל", "יום", "ורוח", "צפונית", "מנשבת", "עם", "כולן"]) ∧
    (w = 4 → w - 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 72).take 10 = ["רבא", "אזל", "לגביה", "רב", "נחמן", "בר", "יצחק", "לא", "אזל", "לגביה"]) ∧
    (wentToGreet «rava» = true ∧ wentToGreet «rav-nahman-b-yitzhak» = false ∧ wentToGreet «rav-nachman-b-yaakov» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourWindsAndTheGoldenChair
