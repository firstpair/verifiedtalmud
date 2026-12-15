import VerifiedTalmud.Catalog
/-! 5a:5–6. The first flag marks lifting, the second placing on an area of four by four. When the object is placed in a basket held in the hand there is also placing, so the transfer is complete. The first flag marks a basket ten handbreadths high, the second one four wide; the Gemara presumes both. Such a basket is a private domain in itself, even in the public domain. -/
namespace Talmud.BasketHeldInTheHand
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "אבא", "מתניתין", "כגון", "(שקבל", "בטרסקל)", "והניח", "ע\"ג", "טרסקל", "דאיכא", "נמי", "הנחה", "והא", "ידו", "קתני", "תני", "טרסקל", "שבידו"]
def paragraph6 : List String := ["התינח", "טרסקל", "ברשות", "היחיד", "אלא", "טרסקל", "שבר\"ה", "רה\"י", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (lifted placed : Bool) : Bool := lifted && placed
abbrev isPrivate (raisedTen wideFour : Bool) : Bool := raisedTen && wideFour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 10).take 3 = ["דאיכא", "נמי", "הנחה"]) ∧
    (liable true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 26).take 2 = ["רה\"י", "הוא"]) ∧
    (isPrivate true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BasketHeldInTheHand
