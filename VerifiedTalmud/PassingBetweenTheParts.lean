import VerifiedTalmud.Catalog
/-! 63b:7–9. Consider a walker with no space around the obstruction. The possibility of passing between parts is relevant only outside a grave, which joins the parts for the cited rule. Within the baraita’s road case compare teruma with the nazirite and Paschal offering. The stricter treatment of a burdened traveler or rider and of known impurity blocks a difference. With hidden impurity on foot the possible route is decisive for teruma. -/
namespace Talmud.PassingBetweenTheParts
open Catalog

def paragraph7 : List String := ["בד\"א", "שמצאו", "שלם", "אבל", "משובר", "או", "מפורק", "אפילו", "אין", "מקום", "לעבור", "חיישינן", "שמא", "בין", "פרקין", "עבר", "ובקבר", "אפילו", "משובר", "ומפורק", "טמא", "מפני", "שקבר", "מצרפו"]
def paragraph8 : List String := ["בד\"א", "במהלך", "ברגליו", "אבל", "טעון", "או", "רכוב", "טמא", "לפי", "שמהלך", "ברגליו", "אפשר", "לו", "שלא", "יגע", "ושלא", "יסיט", "ושלא", "יאהיל", "טעון", "או", "רכוב", "אי", "אפשר", "שלא", "יגע", "ושלא", "יסיט", "ושלא", "יאהיל"]
def paragraph9 : List String := ["בד\"א", "בטומאת", "התהום", "אבל", "טומאה", "ידועה", "שלשתן", "טמאים"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def context63bp5 : List String := ["ת\"ר", "המוצא", "מת", "מוטל", "לרחבה", "של", "דרך", "לתרומה", "טמא", "ובנזיר", "ובעושה", "פסח", "טהור", "בד\"א", "שאין", "לו", "מקום", "לעבור"]
def context63bp6 : List String := ["אבל", "יש", "לו", "מקום", "לעבור", "אף", "לתרומה", "טהור"]
def route (room divided grave : Bool) := room || (divided && !grave)
def exceptionApplies (walking unknown special room : Bool) :=
  walking && unknown && (special || room)

theorem textualCase (d g : Bool) :
    ((words.drop 12).take 4 = ["שמא", "בין", "פרקין", "עבר"] ∧
     (words.drop 21).take 3 = ["מפני", "שקבר", "מצרפו"]) ∧
    (((context63bp6.drop 0).take 8 = ["אבל", "יש", "לו", "מקום", "לעבור", "אף", "לתרומה", "טהור"]) ∧ (route false d g = true ↔ d = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

theorem consequence (w u r : Bool) :
    ((words.drop 27).take 5 = ["אבל", "טעון", "או", "רכוב", "טמא"] ∧
     (words.drop 35).take 4 = ["אפשר", "לו", "שלא", "יגע"] ∧
     (words.drop 57).take 5 = ["אבל", "טומאה", "ידועה", "שלשתן", "טמאים"]) ∧
    (((context63bp5.drop 7).take 6 = ["לתרומה", "טמא", "ובנזיר", "ובעושה", "פסח", "טהור"] ∧ (context63bp6.drop 0).take 8 = ["אבל", "יש", "לו", "מקום", "לעבור", "אף", "לתרומה", "טהור"]) ∧ (exceptionApplies w u true r ≠ exceptionApplies w u false r ↔ w = true ∧ u = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases u <;> cases r <;> decide

end Talmud.PassingBetweenTheParts
