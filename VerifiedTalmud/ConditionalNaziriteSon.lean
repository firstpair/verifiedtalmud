import VerifiedTalmud.Catalog
/-! 13a:6. Two branches of a conditional vow. -/
namespace Talmud.ConditionalNaziriteSon
open Catalog

def words : List String := ["ר\"ש", "אומר", "יאמר", "אם", "היה", "בן", "קיימא", "הריני", "נזיר", "חובה", "ואם", "לאו", "הריני", "נזיר", "נדבה:", "בעא", "מיניה", "רבי", "אבא", "מרב", "הונא", "הריני", "נזיר", "לכשיהיה", "לי", "בן", "והפילה", "אשתו", "והפריש", "קרבן", "וחזרה", "וילדה", "מהו"]

def verdict (p0 : Person) (viable : Bool) :=
  if p0 = «shimon-bar-yochai» then words[if viable then 9 else 14]? else none
theorem casesInText : verdict «shimon-bar-yochai» true = some "חובה" ∧ verdict «shimon-bar-yochai» false = some "נדבה:" ∧
    (words.drop 7).take 2 = (words.drop 12).take 2 := by decide
theorem recover (viable : Bool) :
    (verdict «shimon-bar-yochai» viable = some "חובה" ↔ viable = true) ∧
    (verdict «shimon-bar-yochai» viable = some "נדבה:" ↔ viable = false) := by
  cases viable <;> decide

end Talmud.ConditionalNaziriteSon
