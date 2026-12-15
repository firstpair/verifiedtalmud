import VerifiedTalmud.Catalog
/-! 64a:8–11. Model the objection by allowing one allocation of the phrase. The harness needs it if the goats’ hair analogy is unavailable. Allocate the freed phrase to articles of horse or cow tail hair in the creeping-animal case. -/
namespace Talmud.ReassigningTheSackPhrase
open Catalog

def paragraph8 : List String := ["ומה", "בגד", "ועור", "האמור", "במת", "טמא", "כל", "מעשה", "עזים", "אף", "בגד", "ועור", "האמור", "בשרץ", "טמא", "כל", "מעשה", "עזים"]
def paragraph9 : List String := ["אין", "לי", "אלא", "דבר", "הבא", "מן", "העזים", "מניין", "לרבות", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "תלמוד", "לומר", "או", "שק"]
def paragraph10 : List String := ["והא", "אפיקתיה", "לקילקלי", "וחבק"]
def paragraph11 : List String := ["הני", "מילי", "מקמי", "דליתיה", "ג\"ש", "השתא", "דאתי", "גזירה", "שוה", "אייתור", "ליה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev harness (analogy phraseForHarness : Bool) := analogy || phraseForHarness
abbrev tailHair (phraseForHarness : Bool) := !phraseForHarness

theorem textualCase  :
    ((words.drop 9).take 9 = ["אף", "בגד", "ועור", "האמור", "בשרץ", "טמא", "כל", "מעשה", "עזים"] ∧
     (words.drop 37).take 4 = ["והא", "אפיקתיה", "לקילקלי", "וחבק"]) ∧
    (¬ ∃ h : Bool, harness false h = true ∧ tailHair h = true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨h,h₁,h₂⟩
  cases h <;> simp [harness, tailHair] at *

theorem consequence (h : Bool) :
    ((words.drop 46).take 6 = ["השתא", "דאתי", "גזירה", "שוה", "אייתור", "ליה"]) ∧
    ((harness true h = true ∧ tailHair h = true) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ReassigningTheSackPhrase
