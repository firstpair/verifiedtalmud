import VerifiedTalmud.Catalog
/-! 15a:4–5. The flag marks a defamer rather than one who lay with her; the number is the base payment in shekels. He pays a hundred sela, double the fifty of the one who acted, which the mishna uses to show speech is worse than deed. -/
namespace Talmud.SlanderCostsDoubleTheSeducer
open Catalog

def paragraph4 : List String := ["רבא", "אמר", "דאמר", "קרא", "(דברים", "כב,", "כט)", "ונתן", "האיש", "השוכב", "עמה", "וגו'", "הנאת", "שכיבה", "חמשים", "מכלל", "דאיכא", "מילתא", "אחריתי", "ומאי", "ניהו", "בושת", "ופגם:"]
def paragraph5 : List String := ["מתני׳", "במוציא", "שם", "רע", "להקל", "ולהחמיר", "כיצד", "אחד", "שהוציא", "שם", "רע", "על", "גדולה", "שבכהונה", "ועל", "קטנה", "שבישראל", "נותן", "מאה", "סלע"]

def words : List String := paragraph4 ++ paragraph5
abbrev penalty (slander : Bool) (base : Nat) : Nat := if slander then 2 * base else base

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["הנאת", "שכיבה", "חמשים"]) ∧
    (penalty false 50 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 40).take 3 = ["נותן", "מאה", "סלע"]) ∧
    (penalty true 50 = 100 ∧ penalty true 50 = 2 * penalty false 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlanderCostsDoubleTheSeducer
