import VerifiedTalmud.Catalog
/-! 81b:14–18. A grave joins the parts. Only a pedestrian without a burden can use the gaps under the assumptions of the baraita. Hold the possibility of bypass fixed. The special allowance applies to hidden impurity only. -/
namespace Talmud.APathPastTheScatteredRemains
open Catalog

def paragraph14 : List String := ["גופא", "המוצא", "מת", "מושכב", "לרחבו", "של", "דרך", "לתרומה", "טמא", "לנזיר", "ועושה", "פסח", "טהור"]
def paragraph15 : List String := ["בד\"א", "שאין", "לו", "מקום", "לעבור", "אבל", "יש", "מקום", "לעבור", "אף", "לתרומה", "טהור"]
def paragraph16 : List String := ["בד\"א", "שמצאו", "שלם", "אבל", "משובר", "ומפורק", "טהור", "שמא", "בין", "הפרקים", "עבר", "ובקבר", "אפילו", "משובר", "ומפורק", "טמא", "מפני", "שהקבר", "מצרפו"]
def paragraph17 : List String := ["בד\"א", "במהלך", "ברגליו", "אבל", "טעון", "או", "רכוב", "טמא", "לפי", "שמהלך", "ברגליו", "אפשר", "שלא", "יגע", "ולא", "יאהל", "אבל", "טעון", "או", "רכוב", "אי", "אפשר", "שלא", "יגע", "ולא", "יאהל"]
def paragraph18 : List String := ["בד\"א", "בטומאת", "התהום", "אבל", "בטומאה", "ידועה", "טמא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev bypass (space whole grave freeFoot : Bool) := space || (!whole && !grave && freeFoot)
abbrev clear (route special hidden : Bool) := route || (special && hidden)

theorem textualCase (w g f : Bool) :
    ((words.drop 18).take 7 = ["אבל", "יש", "מקום", "לעבור", "אף", "לתרומה", "טהור"] ∧
     (words.drop 32).take 4 = ["שמא", "בין", "הפרקים", "עבר"] ∧
     (words.drop 41).take 3 = ["מפני", "שהקבר", "מצרפו"] ∧
     (words.drop 44).take 3 = ["בד\"א", "במהלך", "ברגליו"]) ∧
    (bypass false w g f = true ↔ w = false ∧ g = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> cases f <;> decide

theorem consequence (r h : Bool) :
    ((words.drop 7).take 6 = ["לתרומה", "טמא", "לנזיר", "ועושה", "פסח", "טהור"] ∧
     (words.drop 70).take 7 = ["בד\"א", "בטומאת", "התהום", "אבל", "בטומאה", "ידועה", "טמא"]) ∧
    (clear r true h ≠ clear r false h ↔ r = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.APathPastTheScatteredRemains
