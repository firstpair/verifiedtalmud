import VerifiedTalmud.Catalog
/-! 49b:17–18. The flag says whether the argument is for stoning. It is given for a priest’s daughter who committed adultery. -/
namespace Talmud.StoningOrBurning
open Catalog

def paragraph17 : List String := ["סקילה", "שריפה", "כו':", "סקילה", "חמורה", "משריפה", "שכן", "ניתנה", "למגדף", "ולעובד", "ע\"ג", "מאי", "חומרא", "שכן", "פושט", "ידו", "בעיקר"]
def paragraph18 : List String := ["אדרבה", "שריפה", "חמורה", "שכן", "ניתנה", "לבת", "כהן", "שזינתה", "ומאי", "חומרא", "שכן", "מחללת", "את", "אביה"]

def words : List String := paragraph17 ++ paragraph18
abbrev severer2332 (stoning : Bool) : String := if stoning then "blasphemer and idolater" else "priest’s daughter"

theorem textualCase  :
    ((words.drop 6).take 5 = ["שכן", "ניתנה", "למגדף", "ולעובד", "ע\"ג"]) ∧
    (severer2332 true = "blasphemer and idolater") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["אדרבה", "שריפה", "חמורה", "שכן", "ניתנה", "לבת", "כהן", "שזינתה"]) ∧
    (severer2332 false = "priest’s daughter") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoningOrBurning
