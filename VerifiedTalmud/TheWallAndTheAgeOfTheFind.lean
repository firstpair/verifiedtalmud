import VerifiedTalmud.Catalog
/-! 25b:14, 25b:15. Consider a directionless object, as in the later examples. Measure inward from the street and test points strictly off center in a house occupied by its owner. The reply supplies severe rust as evidence for the permitted inference about the age of the find. It leaves the actual identity of the person who concealed it undecided. -/
namespace Talmud.TheWallAndTheAgeOfTheFind
open Catalog

def paragraph14 : List String := ["מתני׳", "מצא", "בגל", "ובכותל", "ישן", "הרי", "אלו", "שלו", "מצא", "בכותל", "חדש", "מחציו", "ולחוץ", "שלו", "מחציו", "ולפנים", "של", "בעל", "הבית", "אם", "היה", "משכירו", "לאחרים", "אפילו", "בתוך", "הבית", "הרי", "אלו", "שלו:"]
def paragraph15 : List String := ["גמ׳", "תנא", "מפני", "שיכול", "לומר", "לו", "של", "אמוריים", "הן", "אטו", "אמורים", "מצנעי", "ישראל", "לא", "מצנעי", "לא", "צריכא"]
def context26ap1 : List String := ["דשתיך", "טפי:"]
def context26ap4 : List String := ["ואלא", "מתני'", "דקתני", "מחציו", "ולחוץ", "שלו", "מחציו", "ולפנים", "של", "בעל", "הבית", "ולחזי", "אי", "קתא", "לגאו", "אי", "קתא", "לבר", "אי", "שנציה", "לגאו", "אי", "שנציה", "לבר", "מתני'", "באודרא", "ונסכא"]
def words : List String := paragraph14 ++ paragraph15

def owner (letOut : Bool) (fromStreet thickness : Nat) :=
  letOut = false ∧ thickness < 2 * fromStreet
def ancientInference (oldWall heavyRust : Bool) := oldWall && heavyRust

theorem midpoint (d width : Nat) :
    ((context26ap4.drop 25).take 2 = ["באודרא", "ונסכא"] ∧
     (words.drop 8).take 11 = ["מצא", "בכותל", "חדש", "מחציו", "ולחוץ", "שלו", "מחציו", "ולפנים", "של", "בעל", "הבית"]) ∧
    (d ≤ width → 2*d ≠ width → ((¬ owner false d width ↔ 2*d < width) ∧ (owner false d width ↔ width < 2*d))) := by
  refine ⟨by decide, ?_⟩
  simp [owner] <;> omega

theorem rust (rusted : Bool) :
    ((context26ap1.drop 0).take 2 = ["דשתיך", "טפי:"] ∧
     (words.drop 31).take 7 = ["מפני", "שיכול", "לומר", "לו", "של", "אמוריים", "הן"] ∧
     (words.drop 38).take 6 = ["אטו", "אמורים", "מצנעי", "ישראל", "לא", "מצנעי"]) ∧
    ((ancientInference true rusted = true ↔ rusted = true) ∧ ancientInference false rusted = false) := by
  refine ⟨by decide, ?_⟩
  cases rusted <;> decide

end Talmud.TheWallAndTheAgeOfTheFind
