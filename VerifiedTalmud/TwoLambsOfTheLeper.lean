import VerifiedTalmud.Catalog
/-! 62b:5–6. The minimum of a plural is two, so “two” in the verse must teach that they be identical. The first flag marks identical lambs, the second that the Torah amplified with “lamb, lamb”. The amplification makes unequal ones valid; without it they would be invalid. -/
namespace Talmud.TwoLambsOfTheLeper
open Catalog

def paragraph5 : List String := ["תניא", "נמי", "הכי", "גבי", "כבשי", "מצורע", "(ויקרא", "יד,", "י)", "יקח", "שני", "כבשים", "מיעוט", "כבשים", "שנים", "מה", "תלמוד", "לומר", "שני", "שיהיו", "שניהן", "שוין", "ומנין", "שאף", "על", "פי", "שאין", "שניהן", "שוין", "כשירין", "תלמוד", "לומר", "כבש", "כבש", "ריבה"]
def paragraph6 : List String := ["טעמא", "דרבי", "רחמנא", "הא", "לא", "רבי", "רחמנא", "הוה", "אמינא", "פסולין", "עיכובא", "מנא", "לן", "סלקא", "דעתך", "אמינא", "תהיה", "כתיב"]

def words : List String := paragraph5 ++ paragraph6
abbrev minPlural : Nat := 2
abbrev validPair (identical amplified : Bool) : Bool := identical || amplified

theorem textualCase (n : Nat) :
    ((words.drop 12).take 3 = ["מיעוט", "כבשים", "שנים"]) ∧
    (n = minPlural → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (i : Bool) :
    ((words.drop 35).take 3 = ["טעמא", "דרבי", "רחמנא"]) ∧
    (validPair false false = false ∧ validPair i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoLambsOfTheLeper
