import VerifiedTalmud.Catalog
/-! 153a:13–14. Compare the two reports only for a find already in hand. -/
namespace Talmud.FoundPouchVersions
open Catalog

def first : List String := ["אמר", "רבא", "דוקא", "כיסו", "אבל", "מציאה", "לא", "פשיטא", "כיסו", "תנן", "מהו", "דתימא", "הוא", "הדין", "אפילו", "מציאה", "והאי", "דקתני", "כיסו", "אורחא", "דמילתא", "קתני", "קמ\"ל", "ולא", "אמרן", "אלא", "דלא", "אתי", "לידיה", "אבל", "אתי", "לידיה", "ככיסיה", "דמי"]
def answer : List String := ["איכא", "דאמרי", "בעי", "רבא", "מציאה", "הבאה", "לידו", "מהו", "כיון", "דאתא", "לידיה", "ככיסיה", "דמי", "או", "דילמא", "כיון", "דלא", "טרח", "בה", "לאו", "ככיסיה", "דמי", "תיקו:"]

def sameAsPouch (p : Person) (later : Bool) : Option Bool :=
  if p = «rava» ∧ later = false then some true else none
theorem contrast : sameAsPouch «rava» false = some true ∧ sameAsPouch «rava» true = none ∧
    answer.getLast? = some "תיקו:" := by decide
theorem shared : (first.drop 32) = ["ככיסיה","דמי"] ∧ ("ככיסיה" ∈ answer) ∧
    sameAsPouch «rava» true ≠ some false := by decide
theorem partialResult (v : Bool) : (∃ b, sameAsPouch «rava» v = some b) ↔ v = false := by
  cases v <;> simp [sameAsPouch]

end Talmud.FoundPouchVersions
