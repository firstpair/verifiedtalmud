import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 173a:20. Rava distinguishes acknowledgment of a paid note from acknowledgment of paid debt.
MODEL: Two nonnegative face amounts. The note wording clears the larger. Debt wording clears both.
-/
namespace Talmud.NoteAndDebt
open Catalog

def left (v : Person) (debt : Bool) (x y : Nat) :=
  if v=«rava» ∧ !debt then min x y else 0

theorem bothPaid (x y : Nat) :
    left «rava» false x y = left «rava» true x y ↔ x=0 ∨ y=0 := by
  simp [left]

theorem balance (x y : Nat) :
    left «rava» false x y + max x y = x+y := by
  simp [left]; omega

theorem separation (x y : Nat) (h : x<y) :
    2*left «rava» false x y < x+y := by
  simp [left]; omega

end Talmud.NoteAndDebt
