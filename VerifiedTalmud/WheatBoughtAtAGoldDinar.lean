import VerifiedTalmud.Catalog
/-! 61b:12. He bought a kor of wheat for a gold dinar, worth twenty-five silver dinars, and the price rose to thirty; g is the seller’s gain if he credits the wheat at the new price. The Gemara asks whether all the cases taught until now were not interest; every case of tarbit is interest, as is every case of neshekh. -/
namespace Talmud.WheatBoughtAtAGoldDinar
open Catalog

def words : List String := ["ואיזהו", "תרבית", "המרבה", "בפירות", "כיצד", "לקח", "הימנו", "חטים", "בדינר", "זהב", "וכו':", "אטו", "כל", "הני", "דאמרינן", "עד", "השתא", "לאו", "רבית", "הוא"]

abbrev boughtAt : Nat := 25
abbrev priceNow : Nat := 30
abbrev isInterest (neshekh tarbit : Bool) : Bool := neshekh || tarbit

theorem textualCase (g : Nat) :
    ((words.drop 5).take 5 = ["לקח", "הימנו", "חטים", "בדינר", "זהב"]) ∧
    (g = priceNow - boughtAt → g = 5) := by
  refine ⟨by decide, ?_⟩
  unfold priceNow boughtAt
  omega

theorem consequence  :
    ((words.drop 11).take 9 = ["אטו", "כל", "הני", "דאמרינן", "עד", "השתא", "לאו", "רבית", "הוא"]) ∧
    (isInterest false true = true ∧ isInterest true false = true ∧ isInterest false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WheatBoughtAtAGoldDinar
