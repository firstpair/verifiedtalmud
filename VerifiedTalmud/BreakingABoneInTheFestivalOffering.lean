import VerifiedTalmud.Catalog
/-! 70a:12. The flags mark a Paschal lamb and a fit offering. If “in it” excludes the festival offering, only a fit Paschal lamb is subject. Ben Teima, whose view the dilemma follows, is not named: the catalog has no entry for him. “In it” excludes a disqualified Paschal lamb, not the festival offering; then a fit festival offering, compared to the Paschal lamb, would be subject too. -/
namespace Talmud.BreakingABoneInTheFestivalOffering
open Catalog

def words : List String := ["איבעיא", "להו", "לבן", "תימא", "יש", "בה", "משום", "שבירת", "עצם", "או", "אין", "בה", "משום", "שבירת", "העצם", "אע\"ג", "דכי", "אקשיה", "רחמנא", "לפסח", "אמר", "קרא", "בו", "בו", "ולא", "בחגיגה", "או", "דילמא", "האי", "בו", "בכשר", "ולא", "בפסול", "הוא", "דאתא"]

abbrev forbiddenBreak (isPaschal isFit : Bool) : Bool := isPaschal && isFit
abbrev otherReading (isPaschal isFit : Bool) : Bool := isFit

theorem textualCase (f : Bool) :
    ((words.drop 20).take 6 = ["אמר", "קרא", "בו", "בו", "ולא", "בחגיגה"]) ∧
    (forbiddenBreak false f = false ∧ forbiddenBreak true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p f : Bool) :
    ((words.drop 28).take 7 = ["האי", "בו", "בכשר", "ולא", "בפסול", "הוא", "דאתא"]) ∧
    (otherReading p f = f) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.BreakingABoneInTheFestivalOffering
