import VerifiedTalmud.Catalog
/-! 8b:2–4. The flags record awareness of the sin before and after it. Code 1 is the inner goat, 2 the outer goat with Yom Kippur, 0 neither. The baraita assigns that case to the goat offered outside together with the day of Yom Kippur. -/
namespace Talmud.WhichGoatAtonesForWhichSin
open Catalog

def paragraph2 : List String := ["אמר", "מר", "מנין", "שיש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "ששעיר", "זה", "תולה", "מנין", "מאי", "קא", "קשיא", "ליה"]
def paragraph3 : List String := ["הכי", "קא", "קשיא", "ליה", "השתא", "דאמרת", "חטאים", "דומיא", "דפשעים", "מה", "פשעים", "דלאו", "בני", "קרבן", "אף", "חטאים", "נמי", "דלאו", "בני", "קרבן", "אימא", "מה", "פשעים", "דלאו", "בני", "קרבן", "לעולם", "אף", "חטאים", "דלאו", "בני", "קרבן", "לעולם", "ומאי", "נינהו", "אין", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "אבל", "יש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "כיון", "דכי", "מתידע", "ליה", "בר", "קרבן", "הוא", "אימא", "לא", "ליתלי"]
def paragraph4 : List String := ["וכי", "תימא", "אין", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "שעיר", "הנעשה", "בחוץ", "ויוה\"כ", "מכפר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
def atonedBy (awareBefore awareAfter : Bool) : Nat := if awareBefore && !awareAfter then 1 else if !awareBefore && awareAfter then 2 else 0

theorem textualCase (a : Bool) :
    ((words.drop 5).take 6 = ["ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף"]) ∧
    (atonedBy true a = 1 ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 91).take 3 = ["שעיר", "הנעשה", "בחוץ"]) ∧
    (atonedBy false true = 2 ∧ atonedBy true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichGoatAtonesForWhichSin
