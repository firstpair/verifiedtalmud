import VerifiedTalmud.Catalog
/-! 38b:5. The first flag marks cooking, the second a vegetable that cooking improves. Cabbage, chard and squash are eaten mainly cooked. Rav Naḥman bar Yitzḥak: garlic and leeks, which cooking spoils, take “by whose word” when boiled. -/
namespace Talmud.BoiledGarlicAndLeeks
open Catalog

def words : List String := ["בשלמא", "כל", "שתחלתו", "שהכל", "נהיה", "בדברו", "שלקו", "בפה\"א", "משכחת", "לה", "בכרבא", "וסלקא", "וקרא", "אלא", "כל", "שתחלתו", "בפה\"א", "שלקו", "שהכל", "היכי", "משכחת", "לה", "א\"ר", "נחמן", "בר", "יצחק", "משכחת", "לה", "בתומי", "וכרתי"]

abbrev adamahWhenCooked (cooked improvedByCooking : Bool) := !cooked || improvedByCooking

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 23).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 5 = ["משכחת", "לה", "בכרבא", "וסלקא", "וקרא"]) ∧
    (adamahWhenCooked true true = true ∧ adamahWhenCooked false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 26).take 4 = ["משכחת", "לה", "בתומי", "וכרתי"]) ∧
    (adamahWhenCooked true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BoiledGarlicAndLeeks
