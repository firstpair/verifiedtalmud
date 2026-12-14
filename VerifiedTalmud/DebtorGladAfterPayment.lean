import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:13–14. The first flag is the note of debt issued against him; the second is its payment. The burden is the evil foretold from his own house; it is resolved when he sees that the one who rose was Absalom. -/
namespace Talmud.DebtorGladAfterPayment
open Catalog

def paragraph13 : List String := ["אמר", "ר'", "שמעון", "בן", "אבישלום", "משל", "למה", "הדבר", "דומה", "לאדם", "שיצא", "עליו", "שטר", "חוב", "קודם", "שפרעו", "היה", "עצב", "לאחר", "שפרעו", "שמח"]
def paragraph14 : List String := ["אף", "כן", "דוד", "כיון", "שאמר", "לו", "הקב\"ה", "(שמואל", "ב", "יב,", "יא)", "הנני", "מקים", "עליך", "רעה", "מביתך", "היה", "עצב", "אמר", "שמא", "עבד", "או", "ממזר", "הוא", "דלא", "חייס", "עלי", "כיון", "דחזא", "דאבשלום", "הוא", "שמח", "משום", "הכי", "אמר", "מזמור:"]

def words : List String := paragraph13 ++ paragraph14
abbrev glad (burdenPending resolved : Bool) := !burdenPending || resolved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-avishalom» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "אבישלום"]) else
  if p = «king-david» then decide ((words.drop 23).take 1 = ["דוד"]) else
  if p = «absalom» then decide ((words.drop 50).take 1 = ["דאבשלום"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-avishalom» = true ∧
     inPassage «king-david» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 14).take 7 = ["קודם", "שפרעו", "היה", "עצב", "לאחר", "שפרעו", "שמח"]) ∧
    (glad true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-avishalom» = true ∧
     inPassage «king-david» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 48).take 5 = ["כיון", "דחזא", "דאבשלום", "הוא", "שמח"]) ∧
    (glad true false = false ∧ glad true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtorGladAfterPayment
