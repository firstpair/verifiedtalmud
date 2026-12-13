import VerifiedTalmud.Catalog
/-! 3b:5. How Rav’s explanation narrows the negative phrase. -/
namespace Talmud.NoMoneyRecipient
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(שמות", "כא,", "יא)", "ויצאה", "חנם", "אין", "כסף", "אין", "כסף", "לאדון", "זה", "אבל", "יש", "כסף", "לאדון", "אחר", "ומאן", "ניהו", "אב"]

def gloss (p q : Person) (other : Bool) :=
  if (p,q) = («rav-yehudah-b-yechezkel»,«rav») then (words.drop (if other then 19 else 14)).take 4 else []
theorem contrast : gloss «rav-yehudah-b-yechezkel» «rav» false = ["אין","כסף","לאדון","זה"] ∧
    gloss «rav-yehudah-b-yechezkel» «rav» true = ["יש","כסף","לאדון","אחר"] := by decide
theorem limits : ((gloss «rav-yehudah-b-yechezkel» «rav» false).drop 1).take 2 = ((gloss «rav-yehudah-b-yechezkel» «rav» true).drop 1).take 2 ∧
    words.getLast? = some "אב" ∧ (words.drop 12).take 2 = (gloss «rav-yehudah-b-yechezkel» «rav» false).take 2 := by decide

end Talmud.NoMoneyRecipient
