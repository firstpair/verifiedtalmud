import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoRepliesConcerningTheFrontplate
/-! 90a:8. The first offering suffices under Torah law but fails the rabbinic requirement in the proposed case. The challenge concerning a non-sacred replacement depends on divergent rulings. Its resolution follows separately. -/
namespace Talmud.YevamotRepeatOfferingChallenge
open Catalog

def words : List String := ["והא", "הכא", "דמדאורייתא", "ארצויי", "מרצה", "דתניא", "על", "מה", "הציץ", "מרצה", "על", "הדם", "ועל", "הבשר", "ועל", "החלב", "שנטמא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "בין", "ביחיד", "בין", "בצבור", "ואמרי", "רבנן", "לא", "הורצה", "וקא", "הדר", "מעייל", "חולין", "לעזרה"]

abbrev repeat105 (torahAccepts sagesAccept : Bool) := torahAccepts && !sagesAccept

abbrev parallelWords := (words.drop 6).take 22

theorem textualCase  :
    ((words.drop 2).take 3 = ["דמדאורייתא", "ארצויי", "מרצה"] ∧
     (words.drop 29).take 4 = ["ואמרי", "רבנן", "לא", "הורצה"] ∧
     parallelWords = ((Talmud.TwoRepliesConcerningTheFrontplate.paragraph8).drop 1).take 22) ∧
    (repeat105 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 33).take 5 = ["וקא", "הדר", "מעייל", "חולין", "לעזרה"]) ∧
    (repeat105 a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YevamotRepeatOfferingChallenge
