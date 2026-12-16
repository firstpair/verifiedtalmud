import VerifiedTalmud.Catalog
/-! 110a:17–18. Compare the untouched offering with the one whose handful was removed and returned. The outside presentation is fixed. The objection asks about nullification of the handful. The two verdicts force any adequate classification to retain more information than togetherness alone. -/
namespace Talmud.TheHandfulReturnedToTheMealOffering
open Catalog

def paragraph17 : List String := ["מתני׳", "מנחה", "שלא", "נקמצה", "והקריבה", "בחוץ", "פטור", "קמצה", "וחזר", "קומצה", "לתוכה", "והקריבו", "בחוץ", "חייב:"]
def paragraph18 : List String := ["גמ׳", "ואמאי", "ליבטלי", "שירים", "לקומץ"]

def words : List String := paragraph17 ++ paragraph18
inductive History114 where | untouched | returned deriving DecidableEq
open History114
abbrev liable114 (h : History114) := decide (h = returned)
abbrev together114 (h : History114) := decide (h = untouched ∨ h = returned)

theorem textualCase  :
    ((words.drop 1).take 6 = ["מנחה", "שלא", "נקמצה", "והקריבה", "בחוץ", "פטור"] ∧
     (words.drop 7).take 7 = ["קמצה", "וחזר", "קומצה", "לתוכה", "והקריבו", "בחוץ", "חייב:"]) ∧
    (together114 untouched = together114 returned ∧ liable114 untouched ≠ liable114 returned) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 1 = ["חייב:"] ∧
     (words.drop 15).take 4 = ["ואמאי", "ליבטלי", "שירים", "לקומץ"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ h, f (together114 h) = liable114 h) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a : f true = false := h untouched
  have b : f true = true := h returned
  simp [a] at b

end Talmud.TheHandfulReturnedToTheMealOffering
