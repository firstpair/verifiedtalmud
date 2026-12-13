import VerifiedTalmud.Catalog

namespace Talmud.WidowEntries
open Catalog

/- SOURCE: Ketubot 96b:3–5.
MODELING: Compare Judah’s explicit allocation with Yose’s general entry. Test only whether the recording advice distinguishes maintenance sales from settlement sales, not whom the property belongs to. -/

def recorded (p : Person) (sales : Nat) (designated : Nat) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (sales=designated)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (True))

theorem contrast (sales : Nat) (designated : Nat) : designated≤sales → (recorded «rabbi-yose-b-chalafta» sales designated ∧ ¬recorded «rabbi-yehudah-b-ilai» sales designated ↔ designated<sales) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold recorded; grind

theorem intersection (sales : Nat) (designated : Nat) : ∀ n : Nat, recorded «rabbi-yehudah-b-ilai» sales designated ↔ recorded «rabbi-yehudah-b-ilai» (sales+n) (designated+n) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold recorded; grind

end Talmud.WidowEntries
