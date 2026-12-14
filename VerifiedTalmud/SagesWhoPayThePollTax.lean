import VerifiedTalmud.Catalog
/-! 73b:7. Paying the tax alone does not decide it; the second flag marks the king’s decree, on which it turns. Their documents lie in the king’s archive, and the king decreed that whoever does not pay the tax is subjugated to whoever pays it; the first flag marks the payment. -/
namespace Talmud.SagesWhoPayThePollTax
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "חזי", "מר", "הני", "רבנן", "דיהבי", "זוזי", "אכרגא", "דאינשי", "ומשעבדי", "בהו", "טפי", "אמר", "ליה", "השתא", "איכו", "שכיבא", "לא", "אמרי", "לכו", "הא", "מילתא", "הכי", "אמר", "רב", "ששת", "מוהרקייהו", "דהני", "בטפסא", "דמלכא", "מנח", "ומלכא", "אמר", "מאן", "דלא", "יהיב", "כרגא", "לשתעביד", "למאן", "דיהיב", "כרגא"]

abbrev mayMakeWork (paidTax kingsDecree : Bool) := paidTax && kingsDecree

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["רב", "פפא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["לרבא", "חזי"]) else
  if p = «rav-sheshet» then decide ((words.drop 28).take 3 = ["רב", "ששת", "מוהרקייהו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 4 = ["דיהבי", "זוזי", "אכרגא", "דאינשי"]) ∧
    (mayMakeWork true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 32).take 3 = ["בטפסא", "דמלכא", "מנח"]) ∧
    (mayMakeWork p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SagesWhoPayThePollTax
