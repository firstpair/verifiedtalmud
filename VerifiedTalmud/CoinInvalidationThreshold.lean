import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 97a:10-11. Rav Huna distinguishes physical cracking from invalidation while Rav Yehuda includes loss of currency by government order.
MODEL: Track the change category in the quoted cases only. Treat local rejection with circulation elsewhere separately from total invalidation.
-/
namespace Talmud.CoinInvalidationThreshold
open Catalog

def test (v : Person) (c g : Prop) := c ∨ v=«rav-yehudah-b-yechezkel» ∧ g

theorem criterion (c g : Prop) :
    test «rav-yehudah-b-yechezkel» c g ∧ ¬test «rav-huna» c g ↔ ¬c ∧ g := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (c g : Prop) (q : test «rav-yehudah-b-yechezkel» c g) :
    (test «rav-huna» c g ↔ test «rav-yehudah-b-yechezkel» c False) ∧ (¬g → c) := by
  simp [test,«rav-huna»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.CoinInvalidationThreshold
