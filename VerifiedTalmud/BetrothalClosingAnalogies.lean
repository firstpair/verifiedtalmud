import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 7b:9-10. Rav Aha son of Rava transmits a closing for the betrothal blessing in Rav Yehuda’s name.
MODEL: Count standard blessing frames from the initial opening and a possible closing. The selector compares the kiddush analogy supporting the closing against the shorter fruit model.
-/
namespace Talmud.BetrothalClosingAnalogies
open Catalog

def test (v w : Person) (k : Prop) (n : Nat) := v=«rav-aha-b-rava» ∧ w=«rav-yehudah-b-yechezkel» ∧ ((k ∧ n=1+1) ∨ (¬k ∧ n=1))

theorem criterion (k : Prop) (n : Nat) (h : test «rav-aha-b-rava» «rav-yehudah-b-yechezkel» k n) :
    (n>1 ↔ k) ∧ ¬test «rav-aha-b-rava» «rav-yehudah-b-yechezkel» (¬k) n := by
  simp [test,«rav-aha-b-rava»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (k l : Prop) (n m : Nat) (h : test «rav-aha-b-rava» «rav-yehudah-b-yechezkel» k n) (q : test «rav-aha-b-rava» «rav-yehudah-b-yechezkel» l m) :
    n+m=3 ↔ ¬(k ↔ l) := by
  simp [test,«rav-aha-b-rava»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.BetrothalClosingAnalogies
