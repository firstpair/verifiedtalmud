import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 7a:3. Rav Yehuda likens rain to Torah. Rava treats the thing compared as lesser than the standard to which it is compared.
MODEL: Apply the two readings to one ordered comparison and then test their compatibility with a reversed or chained simile using arbitrary ranks.
-/
namespace Talmud.RainTeachingRank
open Catalog

def test (v : Person) (subject standard : Nat) := v=«rav-yehudah-b-yechezkel» ∧ subject=standard ∨ v=«rava» ∧ subject<standard

theorem criterion (t r : Nat) :
    (test «rav-yehudah-b-yechezkel» t r ∨ test «rava» t r) ∧ (test «rav-yehudah-b-yechezkel» r t ∨ test «rava» r t) ↔ t=r := by
  simp [test,«rav-yehudah-b-yechezkel»,«rava»] at * <;> grind

theorem boundary (t r z : Nat) (_h : test «rava» t r) (_k : test «rav-yehudah-b-yechezkel» r z ∨ test «rava» r z) :
    test «rava» t z ∧ ¬test «rav-yehudah-b-yechezkel» t z ∧ ¬test «rava» z t := by
  simp [test,«rav-yehudah-b-yechezkel»,«rava»] at * <;> grind

end Talmud.RainTeachingRank
