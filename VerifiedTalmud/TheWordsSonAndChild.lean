import VerifiedTalmud.Catalog
/-! 12b:10. Keep the four birth descriptions in the Mishnah separate. This result concerns the expressed condition for the onset of naziriteship in the listed cases. The second wording covers all four cases. It never loses a case and changes the result for precisely the three not meeting the narrower description. -/
namespace Talmud.TheWordsSonAndChild
open Catalog

def words : List String := ["מתני׳", "הריני", "נזיר", "לכשיהיה", "לי", "בן", "ונולד", "לו", "בן", "הרי", "זה", "נזיר", "נולד", "לו", "בת", "טומטום", "ואנדרוגינוס", "אינו", "נזיר", "אם", "אמר", "כשיהיה", "לי", "ולד", "אפילו", "נולד", "לו", "בת", "טומטום", "ואנדרוגינוס", "הרי", "זה", "נזיר"]

inductive Birth where
  | son | daughter | tumtum | androgynos
  deriving DecidableEq
def activates (child : Bool) (b : Birth) := child || b == .son

theorem textualCase (b : Birth) :
    ((words.drop 3).take 3 = ["לכשיהיה", "לי", "בן"] ∧
     (words.drop 6).take 6 = ["ונולד", "לו", "בן", "הרי", "זה", "נזיר"] ∧
     (words.drop 12).take 7 = ["נולד", "לו", "בת", "טומטום", "ואנדרוגינוס", "אינו", "נזיר"]) ∧
    (activates false b = true ↔ b = .son) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Birth) :
    ((words.drop 21).take 3 = ["כשיהיה", "לי", "ולד"] ∧
     (words.drop 24).take 9 = ["אפילו", "נולד", "לו", "בת", "טומטום", "ואנדרוגינוס", "הרי", "זה", "נזיר"]) ∧
    (activates true b = true ∧ (activates true b ≠ activates false b ↔ b ≠ .son)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheWordsSonAndChild
