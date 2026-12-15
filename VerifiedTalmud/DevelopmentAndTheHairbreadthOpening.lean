import VerifiedTalmud.Catalog
/-! 126b:12–15. Measure openings in whole hairbreadths and hold the other conditions of the contact case fixed. Zero denotes an intact covering in the discrete model. A single hairbreadth already permits contact. -/
namespace Talmud.DevelopmentAndTheHairbreadthOpening
open Catalog

def paragraph12 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "יא,", "לא)", "הטמאים", "לרבות", "ביצת", "השרץ", "וקולית", "השרץ"]
def paragraph13 : List String := ["יכול", "אפי'", "לא", "ריקמה", "ת\"ל", "(ויקרא", "יא,", "כט)", "השרץ", "מה", "שרץ", "שרקם", "אף", "ביצת", "השרץ", "שרקמה"]
def paragraph14 : List String := ["יכול", "אפי'", "לא", "ניקבו", "ת\"ל", "הנוגע", "יטמא", "את", "שאפשר", "ליגע", "טמא", "ואת", "שאי", "אפשר", "ליגע", "טהור"]
def paragraph15 : List String := ["וכמה", "נקיבתה", "כחוט", "השערה", "שאפשר", "ליגע", "כחוט", "השערה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev accessible (width : Nat) := 1 ≤ width
abbrev egg (developed : Bool) (width : Nat) := developed = true ∧ accessible width

theorem textualCase  :
    ((words.drop 6).take 5 = ["לרבות", "ביצת", "השרץ", "וקולית", "השרץ"] ∧
     (words.drop 23).take 4 = ["אף", "ביצת", "השרץ", "שרקמה"]) ∧
    (¬ egg false 1 ∧ egg true 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    ((words.drop 34).take 9 = ["את", "שאפשר", "ליגע", "טמא", "ואת", "שאי", "אפשר", "ליגע", "טהור"] ∧
     (words.drop 43).take 4 = ["וכמה", "נקיבתה", "כחוט", "השערה"]) ∧
    (¬ egg true w ↔ w = 0) := by
  refine ⟨by decide, ?_⟩
  simp [egg, accessible] <;> omega

end Talmud.DevelopmentAndTheHairbreadthOpening
