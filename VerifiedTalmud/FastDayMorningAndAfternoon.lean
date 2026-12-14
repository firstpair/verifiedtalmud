import VerifiedTalmud.Catalog
/-! 30b:7–8. Let q be a quarter of the day. Half goes to the town’s affairs, a quarter to reading and a quarter to prayer. A true flag marks the reversed order. The verse from Ezra places the rising for prayer at the evening offering. -/
namespace Talmud.FastDayMorningAndAfternoon
open Catalog

def paragraph7 : List String := ["היכי", "עבדינן", "אמר", "אביי", "מצפרא", "לפלגיה", "דיומא", "מעיינינן", "במילי", "דמתא", "מפלגיה", "דיומא", "לפניא", "ריבעא", "דיומא", "קרא", "ומפטרי", "וריבעא", "דיומא", "בעו", "רחמי", "שנאמר", "(נחמיה", "ט,", "ג)", "ויקראו", "בספר", "תורת", "ה'", "אלהיהם", "רביעית", "היום", "ורביעית", "(היום)", "מתוודים", "ומשתחוים"]
def paragraph8 : List String := ["ואיפוך", "אנא", "לא", "ס\"ד", "דכתיב", "(עזרא", "ט,", "ד)", "ואלי", "יאספו", "כל", "חרד", "בדברי", "אלהי", "ישראל", "על", "מעל", "הגולה", "ואני", "יושב", "משומם", "עד", "למנחת", "הערב", "וכתיב", "ובמנחת", "הערב", "קמתי", "מתעניתי:"]

def words : List String := paragraph7 ++ paragraph8
abbrev prayerInAfternoon (reversed : Bool) := !reversed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 3 = ["אמר", "אביי", "מצפרא"]) else
  false

theorem textualCase (day q half : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 8 = ["ריבעא", "דיומא", "קרא", "ומפטרי", "וריבעא", "דיומא", "בעו", "רחמי"]) ∧
    (day = 4 * q → half = 2 * q → half + q + q = day) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 54).take 6 = ["ואני", "יושב", "משומם", "עד", "למנחת", "הערב"]) ∧
    (prayerInAfternoon r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FastDayMorningAndAfternoon
