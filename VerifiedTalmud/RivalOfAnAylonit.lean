import VerifiedTalmud.Catalog
/-! 12a:14. The first flag says the forbidden relative among the brother’s wives is an aylonit, the second that her rival would otherwise go free as the rival of a forbidden relative. Rav Asi rules such a rival forbidden; the exemption of rivals does not reach her. Rav Asi here is the Babylonian Amora, catalog rav-assi. The flag says the woman can bear children. “The firstborn that she bears” excludes the aylonit, who cannot, from levirate marriage altogether, so she does not exempt her rival; the rival is forbidden when the aylonit is excluded. -/
namespace Talmud.RivalOfAnAylonit
open Catalog

def words : List String := ["אמר", "רב", "אסי", "צרת", "אילונית", "אסורה", "שנאמר", "(דברים", "כה,", "ו)", "והיה", "הבכור", "אשר", "תלד", "פרט", "לאילונית", "שאינה", "יולדת"]

abbrev excluded (bearsChildren : Bool) : Bool := !bearsChildren
abbrev rivalForbidden (wifeAylonit rivalOtherwiseExempt : Bool) : Bool := wifeAylonit && rivalOtherwiseExempt

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "אסי", "צרת", "אילונית", "אסורה"]) ∧
    (rivalForbidden w r = true ↔ w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 10).take 8 = ["והיה", "הבכור", "אשר", "תלד", "פרט", "לאילונית", "שאינה", "יולדת"]) ∧
    (excluded b = !b ∧ rivalForbidden (excluded false) true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RivalOfAnAylonit
