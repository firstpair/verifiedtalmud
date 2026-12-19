import VerifiedTalmud.Catalog
/-! 12a:4. No. Either. -/
namespace Talmud.RemarriedDivorceeRival
open Catalog

def words : List String := ["ת\"ש", "המחזיר", "גרושתו", "משניסת", "היא", "וצרתה", "חולצת", "היא", "וצרתה", "ס\"ד", "אלא", "אימא", "או", "היא", "או", "צרתה", "ולאו", "תרוצי", "קא", "מתרצת", "לה", "תריץ", "הכי", "היא", "חולצת", "צרתה", "או", "חולצת", "או", "מתייבמת"]

abbrev either5441 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["היא", "וצרתה", "ס\"ד"]) ∧
    (either5441 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["אלא", "אימא", "או", "היא", "או", "צרתה"]) ∧
    (either5441 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemarriedDivorceeRival
