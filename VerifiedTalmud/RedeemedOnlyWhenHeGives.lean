import VerifiedTalmud.Catalog
/-! 102a:3–5. The first flag marks that the money was actually paid, the second that the ruling is at the rabbinic level. A written debt alone does not redeem the son. By Torah law the son is redeemed when the money is given; the Sages ruled that he is not, lest people say one redeems with documents. -/
namespace Talmud.RedeemedOnlyWhenHeGives
open Catalog

def paragraph3 : List String := ["תא", "שמע", "כתב", "לכהן", "שאני", "חייב", "לך", "חמש", "סלעים", "חייב", "ליתן", "לו", "חמש", "סלעים", "ובנו", "אינו", "פדוי"]
def paragraph4 : List String := ["שאני", "התם", "דמשועבד", "ליה", "מדאורייתא", "אי", "הכי", "אמאי", "כתב", "כדי", "לברר", "לו", "כהן"]
def paragraph5 : List String := ["אי", "הכי", "בנו", "אמאי", "אינו", "פדוי", "כדעולא", "דאמר", "עולא", "דבר", "תורה", "פדוי", "לכשיתן", "ומ\"ט", "אמרו", "בנו", "אינו", "פדוי", "גזירה", "שמא", "יאמרו", "פודין", "בשטרות"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev isRedeemed (paidMoney rabbinicLevel : Bool) : Bool := paidMoney && !rabbinicLevel

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 36).take 1 = ["כדעולא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 9).take 8 = ["חייב", "ליתן", "לו", "חמש", "סלעים", "ובנו", "אינו", "פדוי"]) ∧
    (isRedeemed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 39).take 4 = ["דבר", "תורה", "פדוי", "לכשיתן"]) ∧
    (isRedeemed true false = true ∧ isRedeemed true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemedOnlyWhenHeGives
