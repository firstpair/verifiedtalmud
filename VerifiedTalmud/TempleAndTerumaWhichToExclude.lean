import VerifiedTalmud.Catalog
/-! 7a:8–9. The input names the case compared with eating sacred food while impure. Defiling the Temple is like it in being punished by karet, so the Gemara first reasons that it is teruma that “through which” excludes. The Gemara counters that teruma is like sacred food in being a transgression by eating, so each case shares one feature with it. -/
namespace Talmud.TempleAndTerumaWhichToExclude
open Catalog

def paragraph8 : List String := ["הא", "מיעט", "רחמנא", "בה", "אימא", "בה", "למעוטי", "מקדש", "מסתברא", "מקדש", "לא", "ממעטינן", "שכן", "בכרת", "כמותה"]
def paragraph9 : List String := ["אדרבה", "תרומה", "לא", "ממעטינן", "שכן", "אכילה", "כמותה"]

def words : List String := paragraph8 ++ paragraph9
abbrev likeSacredFood (item : String) : List String := if item = "Temple" then ["karet"] else if item = "teruma" then ["eating"] else []

theorem textualCase  :
    ((words.drop 8).take 7 = ["מסתברא", "מקדש", "לא", "ממעטינן", "שכן", "בכרת", "כמותה"]) ∧
    (likeSacredFood "Temple" = ["karet"] ∧ (likeSacredFood "Temple").length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["אדרבה", "תרומה", "לא", "ממעטינן", "שכן", "אכילה", "כמותה"]) ∧
    (likeSacredFood "teruma" = ["eating"] ∧ (likeSacredFood "teruma").length = (likeSacredFood "Temple").length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleAndTerumaWhichToExclude
