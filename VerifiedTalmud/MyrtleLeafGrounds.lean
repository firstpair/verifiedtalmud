import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 146b:8. Rav Ashi explains the restriction by possible detachment rather than the competing spout concern.
MODEL: Compare the stated grounds only. A ready detached leaf removes the detachment concern. Track spout risk separately, without deriving unrestricted permission.
-/
namespace Talmud.MyrtleLeafGrounds
open Catalog

def test (v : Person) (q d s : Prop) := v=«rav-ashi» ∧ ((q ∧ ¬d ∨ ¬q ∧ s))

theorem criterion (d s : Prop) :
    test «rav-ashi» False d s ∧ ¬test «rav-ashi» True d s ↔ d ∧ s := by
  simp [test] at * <;> grind

theorem boundary (d s : Prop) :
    (test «rav-ashi» True d s ↔ test «rav-ashi» False d s) ↔ (d ↔ ¬s) := by
  simp [test] at * <;> grind

end Talmud.MyrtleLeafGrounds
