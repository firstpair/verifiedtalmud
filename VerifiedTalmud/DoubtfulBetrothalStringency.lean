import VerifiedTalmud.Catalog
/-! 73b:5–6. The first flag says the tanna is in doubt. The second says the question is monetary; a doubt is then ruled leniently, and in a matter of prohibition stringently. The first flag says the error concerned two women, where the dispute lies. With one woman all agree that no bill is needed, whichever view is followed. -/
namespace Talmud.DoubtfulBetrothalStringency
open Catalog

def paragraph5 : List String := ["אמר", "רבה", "צריכה", "גט", "מדבריהם", "וכן", "אמר", "רב", "חסדא", "צריכה", "גט", "מדבריהם", "רבא", "אמר", "תנא", "ספוקי", "מספקא", "ליה", "גבי", "ממונא", "לקולא", "גבי", "איסורא", "לחומרא"]
def paragraph6 : List String := ["אמר", "רבה", "מחלוקת", "בטעות", "שתי", "נשים", "אבל", "בטעות", "אשה", "אחת", "דברי", "הכל", "אין", "צריכה", "הימנו", "גט"]

def words : List String := paragraph5 ++ paragraph6
abbrev ruledStrictly (doubt monetary : Bool) := doubt && !monetary
abbrev needsBill (twoWomen strictView : Bool) := twoWomen && strictView

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "צריכה"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["רב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 12).take 3 = ["רבא", "אמר", "תנא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["גבי", "ממונא", "לקולא", "גבי", "איסורא", "לחומרא"]) ∧
    (ruledStrictly true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 10 = ["אבל", "בטעות", "אשה", "אחת", "דברי", "הכל", "אין", "צריכה", "הימנו", "גט"]) ∧
    (needsBill false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DoubtfulBetrothalStringency
