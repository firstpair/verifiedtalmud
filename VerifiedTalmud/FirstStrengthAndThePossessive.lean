import VerifiedTalmud.Catalog
/-! 111b:4–5. Count earlier viable sons separately from pregnancy losses under the stated criterion. The first coordinate tracks the nonviable-birth rule and the second the preceding paternal limitation. -/
namespace Talmud.FirstStrengthAndThePossessive
open Catalog

def paragraph4 : List String := ["ההוא", "מבעיא", "ליה", "לבא", "אחר", "נפלים", "דלהוי", "בכור", "לנחלה", "מי", "שלבו", "דווה", "עליו", "יצא", "זה", "שאין", "לבו", "דווה", "עליו"]
def paragraph5 : List String := ["אם", "כן", "לימא", "קרא", "כי", "הוא", "ראשית", "און", "מאי", "אונו", "שמע", "מינה", "תרתי"]

def words : List String := paragraph4 ++ paragraph5
abbrev first (priorViable losses : Nat) := priorViable + losses = losses
abbrev readings (possessive : Bool) := (true,possessive)

theorem textualCase (n a b : Nat) :
    ((words.drop 3).take 6 = ["לבא", "אחר", "נפלים", "דלהוי", "בכור", "לנחלה"]) ∧
    (first n a ↔ first n b) := by
  refine ⟨by decide, ?_⟩
  unfold first
  omega

theorem consequence  :
    ((words.drop 23).take 9 = ["כי", "הוא", "ראשית", "און", "מאי", "אונו", "שמע", "מינה", "תרתי"]) ∧
    ((readings false).1 = (readings true).1 ∧ (readings false).2 ≠ (readings true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstStrengthAndThePossessive
