import VerifiedTalmud.Catalog
/-! 9a:22–24. The flags mark having taken leave and staying the night in the same city. Then he must take leave again, as Israel took leave of Solomon a second time. The flags mark a mitzva and that others can do it. One weighs which to do oneself only where others can do it; otherwise one does not weigh. The two Sages and Rabbi Shimon ben Yoḥai, whom the English names here, are not named in this Hebrew paragraph. -/
namespace Talmud.TakingLeaveTwiceAndWeighingMitzvot
open Catalog

def paragraph22 : List String := ["אלא", "מכאן", "לתלמיד", "הנפטר", "מרבו", "ולן", "באותה", "העיר", "צריך", "ליפטר", "ממנו", "פעם", "אחרת"]
def paragraph23 : List String := ["א\"ל", "לבריה", "בני", "אדם", "הללו", "אנשים", "של", "צורה", "הם", "זיל", "גביהון", "דליברכוך", "אזל", "אשכחינהו", "דקא", "רמו", "קראי", "אהדדי", "כתיב", "(משלי", "ד,", "כו)", "פלס", "מעגל", "רגלך", "וכל", "דרכיך", "יכונו", "וכתיב", "(משלי", "ה,", "ו)", "אורח", "חיים", "פן", "תפלס"]
def paragraph24 : List String := ["לא", "קשיא", "כאן", "במצוה", "שאפשר", "לעשותה", "ע\"י", "אחרים"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev mustTakeLeaveAgain (parted lodgedInCity : Bool) : Bool := parted && lodgedInCity
abbrev mustWeigh (mitzva doableByOthers : Bool) : Bool := mitzva && doableByOthers

theorem textualCase (l : Bool) :
    ((words.drop 2).take 11 = ["לתלמיד", "הנפטר", "מרבו", "ולן", "באותה", "העיר", "צריך", "ליפטר", "ממנו", "פעם", "אחרת"]) ∧
    (mustTakeLeaveAgain true l = l ∧ mustTakeLeaveAgain false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (o : Bool) :
    ((words.drop 49).take 8 = ["לא", "קשיא", "כאן", "במצוה", "שאפשר", "לעשותה", "ע\"י", "אחרים"]) ∧
    (mustWeigh true o = o ∧ mustWeigh false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TakingLeaveTwiceAndWeighingMitzvot
