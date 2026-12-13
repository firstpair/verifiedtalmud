import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 107a:4-5. Rav Pappa rules out smaller gold coins by practice, Rav Sheshet smaller silver coins by local circulation.
MODEL: Test the dinar inference when the pledge explicitly says coin. Compare the two challenges only, with local circulation referring to small silver.
-/
namespace Talmud.CoinPledgeAlternatives
open Catalog

def test (v : Person) (c s : Prop) := c ∧ (v=«rav-pappa» ∨ v=«rav-sheshet» ∧ ¬s)

theorem criterion (c s : Prop) :
    test «rav-pappa» c s ∧ ¬test «rav-sheshet» c s ↔ c ∧ s := by
  simp [test,«rav-pappa»,«rav-sheshet»] at * <;> grind

theorem boundary (c s : Prop) (h : test «rav-sheshet» c s) :
    test «rav-pappa» c (¬s) ∧ ¬test «rav-sheshet» c (¬s) ∧ ¬test «rav-pappa» (¬c) s := by
  simp [test,«rav-pappa»,«rav-sheshet»] at * <;> grind

end Talmud.CoinPledgeAlternatives
