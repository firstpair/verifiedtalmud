import VerifiedTalmud.Catalog
/-! 57b:11–14. A round stain is pure and an elongated one impure. They are liable when it is found on his cloth or on hers at once; found on hers after a time, they are impure from doubt and exempt. -/
namespace Talmud.StainOnTheClothAndTheOffering
open Catalog

def paragraph11 : List String := ["ת\"ש", "עד", "שהיה", "נתון", "תחת", "הכר", "ונמצא", "עליו", "דם", "אם", "עגול", "טהור", "ואם", "משוך", "טמא"]
def paragraph12 : List String := ["היכי", "דמי", "אי", "דארגישה", "עגול", "אמאי", "טהור", "אלא", "לאו", "דלא", "ארגישה", "וקתני", "משוך", "טמא"]
def paragraph13 : List String := ["לא", "לעולם", "דארגישה", "ואימור", "הרגשת", "עד", "הואי", "משוך", "ודאי", "מגופה", "אתא", "עגול", "טהור"]
def paragraph14 : List String := ["תא", "שמע", "נמצא", "על", "שלו", "טמאין", "וחייבין", "בקרבן", "נמצא", "על", "שלה", "אתיום", "טמאין", "וחייבין", "בקרבן", "נמצא", "על", "שלה", "לאחר", "זמן", "טמאים", "מספק", "ופטורין", "מן", "הקרבן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev clothImpure (round elongated : Bool) := elongated && !round
abbrev owesOffering (onHis onHersAtOnce : Bool) := onHis || onHersAtOnce

theorem textualCase (e : Bool) :
    ((words.drop 9).take 6 = ["אם", "עגול", "טהור", "ואם", "משוך", "טמא"]) ∧
    (clothImpure false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h i : Bool) :
    ((words.drop 57).take 10 = ["נמצא", "על", "שלה", "לאחר", "זמן", "טמאים", "מספק", "ופטורין", "מן", "הקרבן"]) ∧
    (owesOffering h i = false ↔ (h = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

end Talmud.StainOnTheClothAndTheOffering
