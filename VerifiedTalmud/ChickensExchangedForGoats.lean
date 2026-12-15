import VerifiedTalmud.Catalog
/-! 25a:9–10. Follow the property in custody through sale and reinvestment, without treating it as personal wealth. Model the narrated claim and successful identification as joint conditions for receiving the replacement property in this case. -/
namespace Talmud.ChickensExchangedForGoats
open Catalog

def paragraph9 : List String := ["ור'", "חנינא", "בן", "דוסא", "מהיכן", "הוו", "ליה", "עזים", "והא", "עני", "הוי", "ועוד", "אמרו", "חכמים", "אין", "מגדלין", "בהמה", "דקה", "בא\"י", "אמר", "רב", "פנחס", "מעשה", "ועבר", "אדם", "אחד", "על", "פתח", "ביתו", "והניח", "שם", "תרנגולין", "ומצאתן", "אשתו", "של", "ר'", "חנינא", "בן", "דוסא"]
def paragraph10 : List String := ["ואמר", "לה", "אל", "תאכלי", "מביציהן", "והרבו", "ביצים", "ותרנגולין", "והיו", "מצערין", "אותם", "ומכרן", "וקנה", "בדמיהן", "עזים", "פעם", "אחת", "עבר", "אותו", "אדם", "שאבדו", "ממנו", "התרנגולין", "ואמר", "לחבירו", "בכאן", "הנחתי", "התרנגולין", "שלי", "שמע", "ר'", "חנינא", "אמר", "לו", "יש", "לך", "בהן", "סימן", "אמר", "לו", "הן", "נתן", "לו", "סימן", "ונטל", "את", "העזין", "והן", "הן", "עיזי", "דאייתו", "דובי", "בקרנייהו"]

def words : List String := paragraph9 ++ paragraph10
abbrev custody := ["chickens","proceeds","goats"]
abbrev released (claim sign : Bool) := if claim && sign then custody.getLast? else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 0).take 4 = ["ור'", "חנינא", "בן", "דוסא"]) else
  if p = «rav-pinehas» then decide ((words.drop 20).take 2 = ["רב", "פנחס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rav-pinehas» = true ∧
     (words.drop 19).take 4 = ["אמר", "רב", "פנחס", "מעשה"] ∧
     (words.drop 29).take 3 = ["והניח", "שם", "תרנגולין"] ∧
     (words.drop 50).take 4 = ["ומכרן", "וקנה", "בדמיהן", "עזים"]) ∧
    (custody.head? = some "chickens" ∧ custody.getLast? = some "goats" ∧ custody[1]? = some "proceeds") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rav-pinehas» = true ∧
     (words.drop 73).take 4 = ["יש", "לך", "בהן", "סימן"] ∧
     (words.drop 80).take 6 = ["נתן", "לו", "סימן", "ונטל", "את", "העזין"]) ∧
    (released c s = some "goats" ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.ChickensExchangedForGoats
