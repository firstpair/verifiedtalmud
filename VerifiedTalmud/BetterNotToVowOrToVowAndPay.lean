import VerifiedTalmud.Catalog
/-! 9a:6–8. One who does not vow at all; flags: Rabbi Meir’s view, vowing, paying. One who vows and pays. -/
namespace Talmud.BetterNotToVowOrToVowAndPay
open Catalog

def paragraph6 : List String := ["כנדרי", "כשרים", "לא", "אמר", "כלום", "כנדבותם", "נדר", "וכו'", "מאן", "תנא", "דשאני", "ליה", "בין", "נדר", "לנדבה", "לימא", "לא", "רבי", "מאיר", "ולא", "רבי", "יהודה"]
def paragraph7 : List String := ["דתניא", "טוב", "אשר", "לא", "תדור", "וגו'", "(קהלת", "ה)", "טוב", "מזה", "ומזה", "שאינו", "נודר", "כל", "עיקר", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אומר", "טוב", "מזה", "ומזה", "נודר", "ומשלם"]
def paragraph8 : List String := ["אפילו", "תימא", "רבי", "מאיר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev best (meirView vows pays : Bool) : Bool := (meirView && !vows) || (!meirView && vows && pays)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 37).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 3 = ["יהודה", "אומר", "טוב"]) else
  false

theorem textualCase (v p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 7 = ["שאינו", "נודר", "כל", "עיקר", "דברי", "רבי", "מאיר"]) ∧
    (best true v p = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem consequence (v p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 5 = ["טוב", "מזה", "ומזה", "נודר", "ומשלם"]) ∧
    (best false v p = (v && p)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.BetterNotToVowOrToVowAndPay
