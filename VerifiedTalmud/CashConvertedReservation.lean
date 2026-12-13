import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 9:6:2. Rav distinguishes ordinary movable property from reserved cash used to buy land.
MODEL: Test only whether the reservation counts as land. Cash spent on land cannot exceed the reserve and no conclusion depends on disputed recovery wording.
-/
namespace Talmud.CashConvertedReservation
open Catalog

def test (v : Person) (l c p : Nat) := v=«rav» ∧ (p≤c ∧ (0<l ∨ 0<p))

theorem criterion (l c p : Nat) (q : p≤c) :
    test «rav» l c p ∧ ¬test «rav» l c 0 ↔ l=0 ∧ 0<p := by
  simp [test] at * <;> grind

theorem boundary (l c : Nat) :
    test «rav» l c c ↔ 0<l+c := by
  simp [test] at * <;> grind

end Talmud.CashConvertedReservation
