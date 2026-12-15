import VerifiedTalmud.Catalog
/-! 34b:7. Use units of one placement with at least one unit initially in every cup. The calculation includes all four remainders for the base. Under this accounting convention an omission loses nothing only if the last placement exhausted that cup. -/
namespace Talmud.RemaindersFromFourCups
open Catalog

def words : List String := ["מנין", "לחטאת", "שקיבל", "דמה", "בארבעה", "כוסות", "ונתן", "מתנה", "אחת", "מזה", "ומתנה", "אחת", "מזה", "שכולן", "נשפכין", "ליסוד", "תלמוד", "לומר", "ואת", "כל", "דמה", "ישפך"]

abbrev remainder69 (a b c d : Nat) := (a-1) + (b-1) + (c-1) + (d-1)

theorem textualCase (a b c d : Nat) :
    ((words.drop 2).take 11 = ["שקיבל", "דמה", "בארבעה", "כוסות", "ונתן", "מתנה", "אחת", "מזה", "ומתנה", "אחת", "מזה"] ∧
     (words.drop 13).take 3 = ["שכולן", "נשפכין", "ליסוד"]) ∧
    (0 < a → 0 < b → 0 < c → 0 < d → remainder69 a b c d + 4 = a+b+c+d) := by
  refine ⟨by decide, ?_⟩
  unfold remainder69
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 13).take 9 = ["שכולן", "נשפכין", "ליסוד", "תלמוד", "לומר", "ואת", "כל", "דמה", "ישפך"]) ∧
    (0 < d → (remainder69 a b c d = remainder69 a b c 1 ↔ d = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold remainder69
  omega

end Talmud.RemaindersFromFourCups
