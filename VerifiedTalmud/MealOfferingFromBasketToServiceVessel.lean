import VerifiedTalmud.Catalog
/-! 14b:2–3. The flags mark a service vessel and the silver or gold basket he brought it in. It is sanctified only once put in the service vessel. The flags mark removing the handful and putting it in a service vessel. The handful is sanctified once both are done. -/
namespace Talmud.MealOfferingFromBasketToServiceVessel
open Catalog

def paragraph2 : List String := ["כל", "המנחות", "כו'", "ורמינהו", "סדר", "מנחות", "כיצד", "אדם", "מביא", "מנחה", "מתוך", "ביתו", "בקלתות", "של", "כסף", "ושל", "זהב", "ונותנה", "לתוך", "כלי", "שרת", "ומקדשה", "בכלי", "שרת", "ונותן", "עליה", "שמנה", "ולבונתה", "ומוליכה", "אצל", "כהן", "וכהן", "מוליכה", "אצל", "מזבח", "ומגישה", "בקרן", "דרומית", "מערבית", "כנגד", "חודה", "של", "קרן", "ודיו"]
def paragraph3 : List String := ["ומסלק", "את", "הלבונה", "לצד", "אחד", "וקומץ", "ממקום", "שנתרבה", "שמנה", "ונותנו", "לתוך", "כלי", "שרת", "ומקדשו", "בכלי", "שרת", "ומלקט", "את", "לבונתה", "ונותנה", "על", "גביו", "(ומעלה", "אותו", "לגבי", "מזבח)", "ומעלהו", "ומקטירו", "בכלי", "שרת", "ומולחו", "ונותנו", "על", "גבי", "האישים"]

def words : List String := paragraph2 ++ paragraph3
abbrev sanctified (serviceVessel basket : Bool) := serviceVessel && !basket
abbrev handfulSanctified (removed inVessel : Bool) := removed && inVessel

theorem textualCase (b : Bool) :
    ((words.drop 17).take 7 = ["ונותנה", "לתוך", "כלי", "שרת", "ומקדשה", "בכלי", "שרת"]) ∧
    (sanctified true false = true ∧ sanctified false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    ((words.drop 53).take 7 = ["ונותנו", "לתוך", "כלי", "שרת", "ומקדשו", "בכלי", "שרת"]) ∧
    (handfulSanctified true true = true ∧ handfulSanctified r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MealOfferingFromBasketToServiceVessel
