import VerifiedTalmud.Catalog
/-! 26a:3. Rav Yosef’s gloss on the two occupations in the quotation from Jeremiah. -/
namespace Talmud.BalsamAndSnails
open Catalog

def words : List String := ["(ירמיהו", "נב,", "טז)", "ומדלת", "הארץ", "השאיר", "נבוזראדן", "רב", "טבחים", "לכורמים", "וליוגבים", "כורמים", "תני", "רב", "יוסף", "אלו", "מלקטי", "אפרסמון", "מעין", "גדי", "ועד", "רמתא", "יוגבים", "אלו", "ציידי", "חלזון", "מסולמות", "של", "צור", "ועד", "חיפה:"]

def trade (p q : Person) (second : Bool) :=
  if (p,q) = («rav-yosef-b-chiyya»,«nebuzaradan») then (words.drop (if second then 24 else 16)).take 2 else []
def route (second : Bool) := if second then words.drop 26 else (words.drop 18).take 4
theorem readings : trade «rav-yosef-b-chiyya» «nebuzaradan» false = ["מלקטי","אפרסמון"] ∧
    trade «rav-yosef-b-chiyya» «nebuzaradan» true = ["ציידי","חלזון"] ∧ words[6]? = some "נבוזראדן" := by decide
theorem routes : route false = ["מעין","גדי","ועד","רמתא"] ∧
    route true = ["מסולמות","של","צור","ועד","חיפה:"] ∧
    trade «rav-yosef-b-chiyya» «nebuzaradan» true ≠ trade «rav-yosef-b-chiyya» «nebuzaradan» false := by decide
theorem separate (x y : Bool) : trade «rav-yosef-b-chiyya» «nebuzaradan» x = trade «rav-yosef-b-chiyya» «nebuzaradan» y ↔ route x = route y := by
  cases x <;> cases y <;> decide

end Talmud.BalsamAndSnails
