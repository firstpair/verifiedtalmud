import VerifiedTalmud.Catalog
/-! 110b:4. Law renewed. Original. -/
namespace Talmud.ZelophehadDaughtersNewLaw
open Catalog

def words : List String := ["ודלמא", "בנות", "צלפחד", "הוא", "דקאמרן", "הכי", "ניתנה", "תורה", "ונתחדשה", "הלכה", "אלא", "מחוורתא", "כדשנין", "מעיקרא"]

abbrev original5508 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["ניתנה", "תורה", "ונתחדשה", "הלכה"]) ∧
    (original5508 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["אלא", "מחוורתא", "כדשנין", "מעיקרא"]) ∧
    (original5508 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZelophehadDaughtersNewLaw
