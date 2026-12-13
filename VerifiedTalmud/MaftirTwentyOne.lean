import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 23a:12-14. Huna and Yirmeya bar Abba differ over counting the maftir. The objection contrasts twenty-one and twenty-four verses.
MODEL: Leave speakers unassigned. Compare the minimum total at three verses per counted reader with and without counting an honorary extra reading.
-/
namespace Talmud.MaftirTwentyOne
open Catalog

def test (v : Person) (other : Person) (included honoraryDiscount : Prop) (verses : Nat) := v=«rav-huna» ∧ other=«rav-yirmeyah-b-abba» ∧ (included ∧ verses=3*7 ∨ ¬included ∧ (honoraryDiscount ∧ verses=3*7 ∨ ¬honoraryDiscount ∧ verses=3*8))

theorem criterion (i d : Prop) :
    test «rav-huna» «rav-yirmeyah-b-abba» i d 21 ↔ i ∨ d := by
  simp [test,«rav-huna»,«rav-yirmeyah-b-abba»] at * <;> grind

theorem boundary (d : Prop) :
    (∀ i : Prop, test «rav-huna» «rav-yirmeyah-b-abba» i d 21 → i) ↔ ¬d := by
  constructor
  · intro h x
    exact h False (by simp [test,x])
  · intro h i k
    simpa [test,h] using k

end Talmud.MaftirTwentyOne
