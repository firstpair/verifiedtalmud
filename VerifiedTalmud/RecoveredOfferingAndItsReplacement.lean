import VerifiedTalmud.Catalog
/-! 79b:13–14. Assume the lost offering and its replacement are both present. Coordinates count bread sets for the original and replacement respectively. The unchosen animal follows the exclusion for derivatives. Count the three listed kinds without denying their eligibility for the altar. -/
namespace Talmud.RecoveredOfferingAndItsReplacement
open Catalog

def paragraph13 : List String := ["גמ׳", "תנו", "רבנן", "מהו", "אומר", "תודה", "יקריב", "(אם", "על", "תודה", "יקריב)", "מנין", "למפריש", "תודתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ונמצאת", "הראשונה", "והרי", "שתיהן", "עומדות", "מנין", "שאיזה", "מהן", "שירצה", "יקריב", "ולחמה", "עמה", "תלמוד", "לומר", "התודה", "יקריב"]
def paragraph14 : List String := ["יכול", "שתהא", "שניה", "טעונה", "לחם", "תלמוד", "לומר", "יקריבנו", "אחד", "ולא", "שנים", "אחר", "שריבה", "הכתוב", "ומיעט", "מנין", "לרבות", "ולדות", "וחליפות", "ותמורות", "להקרבה", "תלמוד", "לומר", "(ויקרא", "ז,", "יב)", "אם", "על", "תודה", "יכול", "יהו", "טעונות", "לחם", "תלמוד", "לאמר", "והקריב", "על", "זבח", "התודה", "תודה", "טעונה", "לחם", "ולא", "ולדה", "ולא", "חילופה", "ולא", "תמורתה", "טעונין", "לחם"]

def words : List String := paragraph13 ++ paragraph14
abbrev loaves (firstChosen : Bool) := if firstChosen then (1,0) else (0,1)
abbrev derivatives := ["offspring", "replacement", "substitute"]

theorem textualCase (c : Bool) :
    ((words.drop 18).take 5 = ["ונמצאת", "הראשונה", "והרי", "שתיהן", "עומדות"] ∧
     (words.drop 24).take 6 = ["שאיזה", "מהן", "שירצה", "יקריב", "ולחמה", "עמה"]) ∧
    ((loaves c).1 + (loaves c).2 = 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 41).take 4 = ["יקריבנו", "אחד", "ולא", "שנים"] ∧
     (words.drop 73).take 11 = ["תודה", "טעונה", "לחם", "ולא", "ולדה", "ולא", "חילופה", "ולא", "תמורתה", "טעונין", "לחם"]) ∧
    ((if c then (loaves c).2 else (loaves c).1) = 0 ∧ derivatives.length = 3) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RecoveredOfferingAndItsReplacement
