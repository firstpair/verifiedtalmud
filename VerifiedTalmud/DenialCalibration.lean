import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 40a:8. Rabbi Ḥiyya’s one and two ma’a denials support Rav’s denial-based oath condition.
MODEL: Hold all other prerequisites fixed and consider integral inclusive lower cutoffs in ma’a.
-/
namespace Talmud.DenialCalibration
open Catalog

def test (v : Person) (cut denied : Nat) := v=«rav» ∧ cut≤denied

theorem identify (n : Nat) :
    test «rav» n 2 ∧ ¬test «rav» n 1 ↔ n=2 := by
  simp [test] at * <;> omega

theorem transfer (n total admitted : Nat) (a : test «rav» n 2) (b : ¬test «rav» n 1) :
    test «rav» n (total-admitted) ↔ admitted+2≤total := by
  simp [test] at * <;> omega

end Talmud.DenialCalibration
