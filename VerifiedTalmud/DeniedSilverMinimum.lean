import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 48b:13-14. The two-silver minimum is reread as denial under Rav rather than total claim under Samuel.
MODEL: Use a positive minimum in a common subdivision and restrict to valid claim decompositions. Test only the financial threshold.
-/
namespace Talmud.DeniedSilverMinimum
open Catalog

def test (v : Person) (a d t : Nat) := 0<t ∧ (v=«rav» ∧ t≤d ∨ v=«shmuel-(amora)» ∧ t≤a+d)

theorem criterion (a d t : Nat) :
    test «shmuel-(amora)» a d t ∧ ¬test «rav» a d t ↔ d<t ∧ t-d≤a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a d t : Nat) (q : test «shmuel-(amora)» a d t) (h : a+d=t) :
    test «rav» a d t ↔ a=0 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DeniedSilverMinimum
