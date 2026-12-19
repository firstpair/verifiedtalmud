import VerifiedTalmud.Catalog
/-! 29b:10. Restrict the rule to the listed blood services. The intended use must suit the portion and the intended amount must reach an olive. Even correct performance elsewhere supplies no excision for this place defect. Compare the two kinds of improper intent with the act, portion and other permitting services fixed. Assume the subsequent consumption itself qualifies for the penalty. -/
namespace Talmud.ImproperIntentAcrossTheFourServices
open Catalog

def words : List String := ["מתני׳", "זה", "הכלל", "כל", "השוחט", "והמקבל", "והמהלך", "והזורק", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "כזית", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פגול", "וחייבין", "עליו", "כרת", "ובלבד", "שיקריב", "המתיר", "כמצותו"]

inductive Act where
  | slaughter | collect | convey | sprinkle | other
  deriving DecidableEq
inductive Defect where
  | place | time
  deriving DecidableEq
def disqualified (a : Act) (properUse olive : Bool) := a != .other && properUse && olive
def liable (a : Act) (u o permittingCorrect : Bool) (d : Defect) :=
  disqualified a u o && permittingCorrect && d == .time

theorem textualCase (a : Act) (u o : Bool) :
    ((words.drop 3).take 5 = ["כל", "השוחט", "והמקבל", "והמהלך", "והזורק"] ∧
     (words.drop 8).take 9 = ["לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "כזית"] ∧
     (words.drop 17).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]) ∧
    ((disqualified a u o = true ∧ liable a u o true .place = false) ↔ a ≠ .other ∧ u = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> cases o <;> decide

theorem consequence (a : Act) (u o c : Bool) :
    ((words.drop 23).take 6 = ["חוץ", "לזמנו", "פגול", "וחייבין", "עליו", "כרת"] ∧
     (words.drop 29).take 4 = ["ובלבד", "שיקריב", "המתיר", "כמצותו"]) ∧
    (liable a u o c .place ≠ liable a u o c .time ↔ disqualified a u o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  simp [liable]

end Talmud.ImproperIntentAcrossTheFourServices
