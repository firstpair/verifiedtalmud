import VerifiedTalmud.Catalog
/-! 22b:13–14. Measure consecutive durations in integral units with completion strictly before sunrise. Assume water suitable for the alternative and include equality in failure of the strict deadline. -/
namespace Talmud.CoveringAndReadingBeforeSunrise
open Catalog

def paragraph13 : List String := ["מתני׳", "היה", "עומד", "בתפלה", "ונזכר", "שהוא", "בעל", "קרי", "לא", "יפסיק", "אלא", "יקצר"]
def paragraph14 : List String := ["ירד", "לטבול", "אם", "יכול", "לעלות", "ולהתכסות", "ולקרות", "עד", "שלא", "תהא", "הנץ", "החמה", "יעלה", "ויתכסה", "ויקרא", "ואם", "לאו", "יתכסה", "במים", "ויקרא", "ולא", "יתכסה", "לא", "במים", "הרעים", "ולא", "במי", "המשרה", "עד", "שיטיל", "לתוכן", "מים", "וכמה", "ירחיק", "מהן", "ומן", "הצואה", "ד'", "אמות:"]

def words : List String := paragraph13 ++ paragraph14
abbrev outside (rise cover read remaining : Nat) : Prop := rise + cover + read < remaining

theorem textualCase (a c r t : Nat) :
    ((words.drop 14).take 13 = ["אם", "יכול", "לעלות", "ולהתכסות", "ולקרות", "עד", "שלא", "תהא", "הנץ", "החמה", "יעלה", "ויתכסה", "ויקרא"]) ∧
    (outside a c r t ↔ a + c < t ∧ r < t - (a + c)) := by
  refine ⟨by decide, ?_⟩
  unfold outside
  omega

theorem consequence (a c r t : Nat) :
    ((words.drop 27).take 5 = ["ואם", "לאו", "יתכסה", "במים", "ויקרא"]) ∧
    (¬ outside a c r t ↔ t ≤ a + c + r) := by
  refine ⟨by decide, ?_⟩
  unfold outside
  omega

end Talmud.CoveringAndReadingBeforeSunrise
