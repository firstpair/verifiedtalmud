import VerifiedTalmud.Catalog
/-! 43a:10. The flag says whether they are written for both priests and animals. Scab and lichen appear for both, so the Torah writes some twice. -/
namespace Talmud.WriteTheBlemishesOnce
open Catalog

def words : List String := ["ולכתבינהו", "רחמנא", "כולהו", "בחד", "וגרב", "וילפת", "הכא", "והכא", "ולילפו", "מחדא"]

abbrev places2428 (both : Bool) : Nat := if both then 2 else 1

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולכתבינהו", "רחמנא", "כולהו", "בחד"]) ∧
    (places2428 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["וגרב", "וילפת", "הכא", "והכא"]) ∧
    (places2428 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WriteTheBlemishesOnce
