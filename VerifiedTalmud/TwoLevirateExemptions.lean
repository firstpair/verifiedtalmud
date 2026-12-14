import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 96b:9. The baraita exempts the widows in both listed incapacity cases from both levirate procedures.
MODEL: Apply only the stated implication, testing other possible circumstances independently.
-/
namespace Talmud.TwoLevirateExemptions
open Catalog

def test (m i h y : Prop) := (m ∨ i → ¬h ∧ ¬y)

theorem criterion (m i h y : Prop) (q : test m i h y) (k : h ∨ y) :
    ¬m ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (m i h y : Prop) :
    test m i h y ∧ test m i (¬h) (¬y) ↔ ¬m ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.TwoLevirateExemptions
