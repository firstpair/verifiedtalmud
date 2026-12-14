import VerifiedTalmud.Catalog
/-! 14b:4–5. Codes: 0 wine, 1 oil, 2 honey, 3 leaven; the flag marks the remnant after the handful is offered. The first flag marks baskets of silver or gold; the second marks vessels fit to serve as service vessels. -/
namespace Talmud.VesselsForTheSotahsOffering
open Catalog

def paragraph4 : List String := ["קרב", "הקומץ", "שיריה", "נאכלין", "ורשאין", "הכהנים", "ליתן", "לתוכה", "יין", "ושמן", "ודבש", "ואין", "אסורין", "אלא", "מלחמץ"]
def paragraph5 : List String := ["קתני", "מיהא", "בקלתות", "של", "כסף", "ובקלתות", "של", "זהב", "אמר", "רב", "פפא", "אימא", "בכלים", "הראויין", "לכלי", "שרת"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayAdd (ingredient : Nat) (remnant : Bool) : Bool := remnant && ingredient != 3
abbrev fitVessel (silverGold fitForService : Bool) : Bool := silverGold && fitForService

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 25).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 4 = ["ואין", "אסורין", "אלא", "מלחמץ"]) ∧
    (mayAdd 0 true = true ∧ mayAdd 2 true = true ∧ mayAdd 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 26).take 5 = ["אימא", "בכלים", "הראויין", "לכלי", "שרת"]) ∧
    (fitVessel true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.VesselsForTheSotahsOffering
