import VerifiedTalmud.Catalog
/-! 33a:3. Use Abba Shaul’s list of candidates and restrict the test to the stipulated purpose. Either named option can be used. Compare a purpose-only test with the additional demand of respect for the shofar. Identify precisely the case removed by that requirement. -/
namespace Talmud.PolishingAndRespect
open Catalog

def words : List String := ["אבל", "אם", "רצה", "ליתן", "לתוכו", "מים", "או", "יין", "יתן:", "מים", "או", "יין", "אין", "מי", "רגלים", "לא"]
def context33ap4 : List String := ["מתני'", "מני", "אבא", "שאול", "היא", "דתניא", "אבא", "שאול", "אומר", "מים", "או", "יין", "מותר", "כדי", "לצחצחו", "מי", "רגלים", "אסור", "מפני", "הכבוד:"]


inductive Liquid where
  | water | wine | urine
  deriving DecidableEq
def allowed (cleaning : Bool) (x : Liquid) := cleaning && decide (x ≠ .urine)

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((context33ap4.drop 6).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem twoOptions (x : Liquid) :
    (inPassage «abba-shaul» = true ∧
     (context33ap4.drop 9).take 6 = ["מים", "או", "יין", "מותר", "כדי", "לצחצחו"] ∧
     (words.drop 0).take 9 = ["אבל", "אם", "רצה", "ליתן", "לתוכו", "מים", "או", "יין", "יתן:"]) ∧
    (allowed true x = true ↔ x = .water ∨ x = .wine) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem separateVeto (c : Bool) (x : Liquid) :
    (inPassage «abba-shaul» = true ∧
     (context33ap4.drop 15).take 5 = ["מי", "רגלים", "אסור", "מפני", "הכבוד:"] ∧
     (words.drop 9).take 7 = ["מים", "או", "יין", "אין", "מי", "רגלים", "לא"]) ∧
    (allowed c x ≠ c ↔ c = true ∧ x = .urine) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases x <;> decide

end Talmud.PolishingAndRespect
