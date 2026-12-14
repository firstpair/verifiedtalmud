import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 74a:3. Rav Nahman transmits Rav’s presumption about a prohibited ring lost from a mixture.
MODEL: Distinguish the chosen attribution from physical certainty. Divide one prohibited ring between a lost singleton and the hundred remaining rings.
-/
namespace Talmud.LostRingPossibility
open Catalog

def test (v w : Person) (l r : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav» ∧ (l+r=1)

theorem criterion (l r : Nat) (h : test «rav-nachman-b-yaakov» «rav» l r) :
    test «rav-nachman-b-yaakov» «rav» r l ∧ r≠l ∧ (l=0 ∨ r=0) := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

theorem boundary (r : Nat) :
    test «rav-nachman-b-yaakov» «rav» 1 r ↔ r=0 := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

end Talmud.LostRingPossibility
