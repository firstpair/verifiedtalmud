import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 32b:12. Rav Ashi invokes riverbank material subject to advance designation, followed by a separate allowance for ash.
MODEL: Test only the reported grounds for oven sealing, without extending the clay conditions to ash.
-/
namespace Talmud.EuphratesClayScope
open Catalog

def test (v : Person) (b r a : Prop) := v=«rav-ashi» ∧ (b ∨ r ∧ a)

theorem criterion (b r a : Prop) :
    test «rav-ashi» b r a ∧ ¬test «rav-ashi» b r False ↔ ¬b ∧ r ∧ a := by
  simp [test] at * <;> grind

theorem boundary (b r a : Prop) :
    test «rav-ashi» b False a ∧ test «rav-ashi» b r False ↔ b := by
  simp [test] at * <;> grind

end Talmud.EuphratesClayScope
