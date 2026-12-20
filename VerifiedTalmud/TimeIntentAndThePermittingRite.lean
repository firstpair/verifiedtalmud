import VerifiedTalmud.Catalog
import VerifiedTalmud.DeterminationOfTheExtraFrankincense
/-! 12a:1. The time case begins on the previous side. Distinguish the invalidity of the offering from liability for consuming it. The general rule adds the condition of proper completion. With proper performance apart from the time intention, take each false flag as silence. The four positions represent removing, placing in the vessel, conveying and burning. Even the last alone suffices. -/
namespace Talmud.TimeIntentAndThePermittingRite
open Catalog

def words : List String := ["פיגול", "וחייבין", "עליו", "כרת"]
def context11bp13 : List String := ["מתני׳", "הקומץ", "את", "המנחה", "לאכול", "שיריה", "בחוץ", "או", "כזית", "משיריה", "בחוץ", "להקטיר", "קומצה", "בחוץ", "או", "כזית", "קומצה", "בחוץ", "או", "להקטיר", "לבונתה", "בחוץ", "פסול", "ואין", "בו", "כרת", "לאכול", "שיריה", "למחר", "או", "כזית", "משיריה", "למחר", "להקטיר", "קומצה", "למחר", "או", "כזית", "מקומצה", "למחר", "או", "להקטיר", "לבונה", "למחר"]
def context12ap2 : List String := ["זה", "הכלל", "כל", "הקומץ", "[או]", "נותן", "בכלי", "המוליך", "המקטיר", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת", "ובלבד", "שיקריב", "המתיר", "כמצותו"]
def context12ap3 : List String := ["כיצד", "קרב", "המתיר", "כמצותו", "קמץ", "בשתיקה", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו", "או", "שקמץ", "חוץ", "לזמנו", "נתן", "בכלי", "והוליך", "והקטיר", "בשתיקה", "או", "שקמץ", "ונתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו", "זהו", "שקרב", "המתיר", "כמצותו"]


open DeterminationOfTheExtraFrankincense
def timeAtAnyStage (take setDown carry burn : Bool) := take || setDown || carry || burn

theorem qualification (r : Bool) :
    ((context11bp13.drop 26).take 3 = ["לאכול", "שיריה", "למחר"] ∧
     (context12ap2.drop 17).take 12 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"] ∧
     (context12ap2.drop 29).take 4 = ["ובלבד", "שיקריב", "המתיר", "כמצותו"] ∧
     (words.drop 0).take 4 = ["פיגול", "וחייבין", "עליו", "כרת"]) ∧
    (consequence false true r = (true,r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem singleStage (a b c d : Bool) :
    ((context12ap2.drop 29).take 4 = ["ובלבד", "שיקריב", "המתיר", "כמצותו"] ∧
     (context12ap3.drop 4).take 8 = ["קמץ", "בשתיקה", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו"] ∧
     (words.drop 0).take 4 = ["פיגול", "וחייבין", "עליו", "כרת"]) ∧
    ((consequence false (timeAtAnyStage a b c d) true).2 = false ↔ a = false ∧ b = false ∧ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.TimeIntentAndThePermittingRite
