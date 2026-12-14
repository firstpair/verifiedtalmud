import VerifiedTalmud.Catalog
/-! 21a:15. Only if the seller knows it will be consumed before Passover. The flags are: following Beit Hillel, eating still permitted, consumed before Passover. Whenever one may eat leaven one may sell it, whether or not the buyer will finish it in time. The mishna’s “and sell it” excludes Beit Shammai’s view. -/
namespace Talmud.WheneverEatingIsAllowedSelling
open Catalog

def words : List String := ["ומוכרו", "לנכרי:", "פשיטא", "לאפוקי", "מהאי", "תנא", "דתניא", "ב\"ש", "אומרים", "לא", "ימכור", "אדם", "חמצו", "לנכרי", "אא\"כ", "יודע", "בו", "שיכלה", "קודם", "פסח", "וב\"ה", "אומרים", "כל", "שעה", "שמותר", "לאכול", "מותר", "למכור"]

abbrev maySell (hillel mayEat consumedBefore : Bool) : Bool := if hillel then mayEat else consumedBefore

theorem textualCase (e : Bool) :
    ((words.drop 9).take 11 = ["לא", "ימכור", "אדם", "חמצו", "לנכרי", "אא\"כ", "יודע", "בו", "שיכלה", "קודם", "פסח"]) ∧
    (maySell false e false = false ∧ maySell false e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    ((words.drop 22).take 6 = ["כל", "שעה", "שמותר", "לאכול", "מותר", "למכור"]) ∧
    (maySell true true c = true ∧ maySell true false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WheneverEatingIsAllowedSelling
