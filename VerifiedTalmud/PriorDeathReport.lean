import VerifiedTalmud.Catalog
/-! 32b:7–9. Both cases assume no testimony in court. -/
namespace Talmud.PriorDeathReport
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הכל", "מודים", "בעד", "מיתה", "שהוא", "חייב", "והכל", "מודים", "בעד", "מיתה", "שהוא", "פטור"]

def decision (p : Person) (wifeTold : Bool) :=
  if p = «rav-pappa» then words[if wifeTold then 14 else 8]? else none
theorem difference : decision «rav-pappa» true = some "פטור" ∧ decision «rav-pappa» false = some "חייב" ∧
    (words.drop 4).take 4 = (words.drop 10).take 4 := by decide
theorem decisive (x y : Bool) : decision «rav-pappa» x = decision «rav-pappa» y ↔ x = y := by
  cases x <;> cases y <;> decide

end Talmud.PriorDeathReport
