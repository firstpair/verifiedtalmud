import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 28b:12-15. Rav reads the requirement as leaving no majority behind. Rav Kahana requires a positive majority.
MODEL: Compare the underlying numerical readings before the rabbinic safeguard. Leave the bare Rav Kahana unlinked.
-/
namespace Talmud.DividedMeasure
open Catalog

def test (v : Person) (done leftOver : Nat) := v=«rav» ∧ leftOver≤done

theorem tie (a b : Nat) :
    (test «rav» a b ∧ ¬b<a) ↔ a=b := by
  simp [test] at * <;> omega

theorem parity (n : Nat) :
    test «rav» (n/2) (n-n/2) ↔ n%2=0 := by
  simp [test] at * <;> omega

end Talmud.DividedMeasure
