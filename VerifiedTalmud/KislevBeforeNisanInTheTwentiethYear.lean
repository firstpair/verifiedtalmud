import VerifiedTalmud.Catalog
/-! 3b:3–5. Months are numbered from Nisan (1) to Adar (12), so Kislev is 9 and Tishrei 7; pos gives a month’s place in a year that starts at the given month. Counting the king’s years from Tishrei, Kislev of the twentieth year precedes its Nisan. Hanani, Nehemiah’s brother, and King Artaxerxes have no catalog entry. If the year began in Nisan, Nisan of the twentieth year would come before its Kislev, against the order the baraita gives. -/
namespace Talmud.KislevBeforeNisanInTheTwentiethYear
open Catalog

def paragraph3 : List String := ["לא", "ס\"ד", "דתניא", "דברים", "שאמר", "חנני", "לנחמיה", "בכסליו", "אמרן", "נחמיה", "למלך", "בניסן"]
def paragraph4 : List String := ["דברים", "שאמר", "חנני", "לנחמיה", "בכסליו", "שנאמר", "(נחמיה", "א,", "א)", "דברי", "נחמיה", "בן", "חכליה", "ויהי", "בחדש", "כסליו", "שנת", "עשרים", "ואני", "הייתי", "בשושן", "הבירה", "ויבא", "חנני", "אחד", "מאחי", "הוא", "ואנשים", "מיהודה", "ואשאלם", "על", "היהודים", "הפליטה", "אשר", "נשארו", "מן", "השבי", "ועל", "ירושלם", "ויאמרו", "לי", "הנשארים", "אשר", "נשארו", "מן", "השבי", "שם", "במדינה", "ברעה", "גדולה", "ובחרפה", "וחומת", "ירושלם", "מפורצת", "ושעריה", "נצתו", "באש"]
def paragraph5 : List String := ["אמרן", "נחמיה", "למלך", "בניסן", "שנאמר", "(נחמיה", "ב,", "א)", "ויהי", "בחדש", "ניסן", "שנת", "עשרים", "לארתחשסתא", "המלך", "יין", "לפניו", "ואשא", "את", "היין", "ואתנה", "למלך", "ולא", "הייתי", "רע", "לפניו", "ויאמר", "לי", "המלך", "מדוע", "פניך", "רעים", "ואתה", "אינך", "חולה", "אין", "זה", "כי", "אם", "רע", "לב", "ואירא", "הרבה", "מאד", "ואומר", "למלך", "המלך", "לעולם", "יחיה", "מדוע", "לא", "ירעו", "פני", "אשר", "העיר", "בית", "קברות", "אבותי", "חרבה", "ושעריה", "אוכלו", "באש"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev pos (start month : Nat) : Nat := (month + 12 - start) % 12

def inPassage (p : Person) : Bool :=
  if p = «nehemiah» then decide ((words.drop 5).take 2 = ["חנני", "לנחמיה"]) else
  false

theorem textualCase  :
    (inPassage «nehemiah» = true ∧
     (words.drop 3).take 9 = ["דברים", "שאמר", "חנני", "לנחמיה", "בכסליו", "אמרן", "נחמיה", "למלך", "בניסן"]) ∧
    (pos 7 9 < pos 7 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nehemiah» = true ∧
     (words.drop 77).take 5 = ["ויהי", "בחדש", "ניסן", "שנת", "עשרים"]) ∧
    (pos 1 1 < pos 1 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KislevBeforeNisanInTheTwentiethYear
