import VerifiedTalmud.Catalog
/-! 100b:9–10. Before they were sanctified in a service vessel; afterward never. The flags mark sanctification and impurity. Redemption is stated only for an animal; the first flag marks an animal. -/
namespace Talmud.ImpureMealOfferingsAndRedemption
open Catalog

def paragraph9 : List String := ["מתני׳", "המנחות", "והנסכים", "שנטמאו", "עד", "שלא", "קדשו", "בכלי", "יש", "להם", "פדיון", "משקידשו", "בכלי", "אין", "להם", "פדיון"]
def paragraph10 : List String := ["העופות", "והעצים", "והלבונה", "וכלי", "שרת", "משנטמאו", "אין", "להן", "פדיון", "שלא", "נאמר", "פדיון", "אלא", "בבהמה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev redeemable (sanctified impure : Bool) := impure && !sanctified
abbrev hasRedemption (isAnimal impure : Bool) := isAnimal

theorem textualCase (s : Bool) :
    ((words.drop 3).take 8 = ["שנטמאו", "עד", "שלא", "קדשו", "בכלי", "יש", "להם", "פדיון"]) ∧
    (redeemable s true = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    ((words.drop 25).take 4 = ["שלא", "נאמר", "פדיון", "אלא"]) ∧
    (hasRedemption false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImpureMealOfferingsAndRedemption
