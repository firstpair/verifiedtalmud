import VerifiedTalmud.Catalog
/-! 65a:12–13. The rejected suggestion would extend the father’s credibility to the mother. The model holds other conditions of this comparison fixed. The first coordinate records whom the man says he betrothed and the second whom the woman names. The second example reverses those claims. -/
namespace Talmud.TheTwoReversedBetrothalClaims
open Catalog

def paragraph12 : List String := ["קידשתיך", "והיא", "אומרת", "וכו'", "הא", "תו", "למה", "לי", "איצטריך", "ס\"ד", "אמינא", "מדאורייתא", "הימניה", "רחמנא", "לאב", "מדרבנן", "הימנוה", "לדידה", "ותיתסר", "ברתה", "בדיבורה", "קא", "משמע", "לן"]
def paragraph13 : List String := ["קידשתי", "את", "בתך", "וכו'", "הא", "תו", "למה", "לי", "איידי", "דתנא", "הא", "תנא", "נמי", "הא"]

def words : List String := paragraph12 ++ paragraph13
inductive Claimed where | mother | daughter deriving DecidableEq
abbrev first := (Claimed.mother,Claimed.daughter)
abbrev second := (Claimed.daughter,Claimed.mother)
abbrev bindsDaughter (father : Bool) := father

theorem textualCase  :
    ((words.drop 11).take 4 = ["מדאורייתא", "הימניה", "רחמנא", "לאב"] ∧
     (words.drop 18).take 6 = ["ותיתסר", "ברתה", "בדיבורה", "קא", "משמע", "לן"]) ∧
    (bindsDaughter true = true ∧ bindsDaughter false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["קידשתי", "את", "בתך", "וכו'"] ∧
     (words.drop 32).take 6 = ["איידי", "דתנא", "הא", "תנא", "נמי", "הא"]) ∧
    (second = first.swap ∧ second ≠ first) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoReversedBetrothalClaims
