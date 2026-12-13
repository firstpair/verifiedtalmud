import VerifiedTalmud.Catalog
/-! 94a:11. Why a verse and a dispute can both concern leather. -/
namespace Talmud.WashableLeather
open Catalog

def words : List String := ["אמר", "רבא", "ומי", "איכא", "למאן", "דאמר", "עור", "לאו", "בר", "כיבוס", "הוא", "והכתיב", "(ויקרא", "יג,", "נח)", "והבגד", "או", "השתי", "או", "הערב", "או", "כל", "כלי", "העור", "אשר", "תכבס", "אלא", "אמר", "רבא", "קרא", "ומתניתין", "ברכין", "כי", "פליגי", "בקשין"]

def topic (p : Person) (disagreement : Bool) := if p = «rava» then words[if disagreement then 34 else 31]? else none
theorem clauses : topic «rava» false = some "ברכין" ∧ topic «rava» true = some "בקשין" ∧
    (words.drop 22).take 4 = ["כלי","העור","אשר","תכבס"] := by decide
theorem identify (x y : Bool) : topic «rava» x = topic «rava» y ↔ x = y := by
  cases x <;> cases y <;> decide

end Talmud.WashableLeather
