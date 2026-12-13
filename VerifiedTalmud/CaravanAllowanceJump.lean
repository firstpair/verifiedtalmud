import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 16b:27-28. Rav Nahman reports Shmuel’s two-unit allowance for one or two and six for three.
MODEL: Test the challenged report only up to three. Use whole beit seah and ask when a single enclosure becomes admissible after a change in party size.
-/
namespace Talmud.CaravanAllowanceJump
open Catalog

def test (v w : Person) (n a : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«shmuel-(amora)» ∧ ((n=1 ∨ n=2) ∧ a≤2 ∨ n=3 ∧ a≤6)

theorem criterion (n a : Nat) :
    ¬test «rav-nachman-b-yaakov» «shmuel-(amora)» n a ∧ test «rav-nachman-b-yaakov» «shmuel-(amora)» (n+1) a ∧ 0<n ↔ n=2 ∧ 2<a ∧ a≤6 := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b : Nat) (p : test «rav-nachman-b-yaakov» «shmuel-(amora)» 1 a) (q : test «rav-nachman-b-yaakov» «shmuel-(amora)» 2 b) :
    test «rav-nachman-b-yaakov» «shmuel-(amora)» 3 (a+b+2) ∧ (¬test «rav-nachman-b-yaakov» «shmuel-(amora)» 3 (a+b+3) ↔ a=2 ∧ b=2) := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

end Talmud.CaravanAllowanceJump
