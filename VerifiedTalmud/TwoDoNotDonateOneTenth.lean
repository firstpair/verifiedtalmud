import VerifiedTalmud.Catalog
/-! 104b:4–5. Two may not donate one tenth of flour together, but may jointly donate burnt offerings, peace offerings and birds. The flag marks a meal offering; two donors are counted. A single person may donate a libation meal offering every day. -/
namespace Talmud.TwoDoNotDonateOneTenth
open Catalog

def paragraph4 : List String := ["אין", "שנים", "מתנדבין", "עשרון", "אחד", "אבל", "מתנדבין", "עולה", "ושלמים", "ועוף", "אפילו", "פרידה", "אחת:"]
def paragraph5 : List String := ["גמ׳", "אמר", "רבא", "מדברי", "שניהם", "נלמוד", "מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayDonateJointly (mealOffering : Bool) (donors : Nat) : Bool := !mealOffering || decide (donors ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אין", "שנים", "מתנדבין", "עשרון", "אחד"]) ∧
    (mayDonateJointly m 2 = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]) ∧
    (mayDonateJointly m 1 = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoDoNotDonateOneTenth
