import VerifiedTalmud.Catalog
/-! 26a:14–15. The flag says whether the animal is on the thigh. The slaughter, not slaughterer. -/
namespace Talmud.SlaughterOnTheThigh
open Catalog

def paragraph14 : List String := ["תלה", "ושחט", "מהו", "א\"ל", "כשרה", "א\"ל", "אישתבשת", "בעינן", "שחיטה", "על", "ירך", "וליכא"]
def paragraph15 : List String := ["נתלה", "ושחט", "מהו", "אמר", "ליה", "פסולה", "אמר", "ליה", "אישתבשת", "שחיטה", "על", "ירך", "ולא", "שוחט", "על", "ירך"]

def words : List String := paragraph14 ++ paragraph15
abbrev valid4008 (animalOnThigh : Bool) : Bool := animalOnThigh

theorem textualCase  :
    ((words.drop 7).take 5 = ["בעינן", "שחיטה", "על", "ירך", "וליכא"]) ∧
    (valid4008 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["שחיטה", "על", "ירך", "ולא", "שוחט", "על", "ירך"]) ∧
    (valid4008 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterOnTheThigh
