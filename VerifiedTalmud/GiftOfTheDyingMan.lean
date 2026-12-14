import VerifiedTalmud.Catalog
/-! 153b:1. The first flag marks his death, the second a recovery in between. His grave shows that he died, so Rabba presumes no recovery. Rabba is Rabbah bar Naḥmani, Abaye’s teacher. A ship whose passengers mostly perish still gets the stringencies of the living; the sick mostly live, so all the more. The argument of livingWeight marks that most perish. -/
namespace Talmud.GiftOfTheDyingMan
open Catalog

def words : List String := ["אמר", "רבה", "הרי", "מת", "והרי", "קברו", "מוכיח", "עליו", "אמר", "ליה", "אביי", "השתא", "ומה", "ספינה", "שרובן", "לאבד", "נותנין", "עליהן", "חומרי", "חיים", "וחומרי", "מתים", "חולין", "שרוב", "חולין", "לחיים", "לא", "כל", "שכן"]

abbrev giftStands (died recovered : Bool) := died && !recovered
abbrev livingWeight (mostPerish : Bool) : Nat := if mostPerish then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["הרי", "מת", "והרי", "קברו", "מוכיח", "עליו"]) ∧
    (giftStands true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 6 = ["שרוב", "חולין", "לחיים", "לא", "כל", "שכן"]) ∧
    (livingWeight false > livingWeight true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftOfTheDyingMan
