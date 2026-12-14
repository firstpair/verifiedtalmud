import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 7b:6. Rabbi Abba’s account of Rav Huna distinguishes presence from waiting time.
MODEL: Model compatibility with a proposed minimum delay and a rule requiring presence where the original declaration was in person. Count whole time units.
-/
namespace Talmud.ImmediateReleasePrecedent
open Catalog

def test (v w : Person) (p r : Prop) (m t : Nat) := v=«rabbi-abba» ∧ w=«rav-huna» ∧ (m≤t ∧ (p → r))

theorem criterion (m : Nat) :
    test «rabbi-abba» «rav-huna» True True m 0 ↔ m=0 := by
  simp [test,«rabbi-abba»,«rav-huna»] at * <;> grind

theorem boundary (m t : Nat) (h : test «rabbi-abba» «rav-huna» True True m t) :
    ¬test «rabbi-abba» «rav-huna» True False m (t+1) ∧ test «rabbi-abba» «rav-huna» False False m t := by
  simp [test,«rabbi-abba»,«rav-huna»] at * <;> grind

end Talmud.ImmediateReleasePrecedent
