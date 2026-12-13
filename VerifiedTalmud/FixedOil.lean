import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 15b:15-16. Rava explains Rabbi Meir by fixing the accompanying oil at slaughter. A later log could come separately.
MODEL: Represent simultaneous presentation and subsequent fixation only. No universal deadline inferred from ten days.
-/
namespace Talmud.FixedOil
open Catalog

def test (v : Person) (authority : Person) (offering oil now : Nat) := v=«rava» ∧ authority=«rabbi-meir» ∧ oil=offering ∧ offering≤now

theorem delay (o d n : Nat) (h : o≤n) :
    test «rava» «rabbi-meir» o (o+d) n ↔ d=0 := by
  simp [test,«rabbi-meir»,«rava»] at * <;> omega

theorem stable (o a n k : Nat) (h : test «rava» «rabbi-meir» o a n) :
    test «rava» «rabbi-meir» o a (n+k) ∧ ¬test «rava» «rabbi-meir» o (a+k+1) (n+k+1) := by
  simp [test,«rabbi-meir»,«rava»] at * <;> omega

end Talmud.FixedOil
