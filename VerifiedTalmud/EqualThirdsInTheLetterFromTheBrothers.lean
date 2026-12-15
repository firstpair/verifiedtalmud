import VerifiedTalmud.Catalog
/-! 111a:26. Interpret the letter as a partition of a fixed period into whole units, without evaluating the health claims. Use nonnegative integer units for sitting, standing and walking. -/
namespace Talmud.EqualThirdsInTheLetterFromTheBrothers
open Catalog

def words : List String := ["ואם", "אין", "אתה", "עולה", "הזהר", "בשלשה", "דברים", "אל", "תרבה", "בישיבה", "שישיבה", "קשה", "לתחתוניות", "ואל", "תרבה", "בעמידה", "שעמידה", "קשה", "ללב", "ואל", "תרבה", "בהליכה", "שהליכה", "קשה", "לעינים", "אלא", "שליש", "בישיבה", "שליש", "בעמידה", "שליש", "בהילוך"]

abbrev balanced (s t w : Nat) := s = t ∧ t = w

theorem textualCase (s t w : Nat) :
    ((words.drop 4).take 3 = ["הזהר", "בשלשה", "דברים"] ∧
     (words.drop 26).take 6 = ["שליש", "בישיבה", "שליש", "בעמידה", "שליש", "בהילוך"]) ∧
    (balanced s t w → s+t+w = 3*s) := by
  refine ⟨by decide, ?_⟩
  unfold balanced
  omega

theorem consequence (s t w n : Nat) :
    ((words.drop 26).take 6 = ["שליש", "בישיבה", "שליש", "בעמידה", "שליש", "בהילוך"]) ∧
    (s+t+w = 3*n → (balanced s t w ↔ s = n ∧ t = n ∧ w = n)) := by
  refine ⟨by decide, ?_⟩
  unfold balanced
  omega

end Talmud.EqualThirdsInTheLetterFromTheBrothers
