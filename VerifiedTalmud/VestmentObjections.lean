import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 23b:14-15. Rabbi Judah HaNasi objects to Rabbi Dosa’s reuse on grounds of the belt and descent in sanctity.
MODEL: Test survival of those two objections alone. No assertion that avoiding both suffices legally.
-/
namespace Talmud.VestmentObjections
open Catalog

def test (v : Person) (sameBelt descent : Prop) := v=«rabi» ∧ sameBelt ∧ ¬descent

theorem singleRepair (b d : Prop) :
    (test «rabi» True d ∨ test «rabi» b False) ↔ ¬(¬b ∧ d) := by
  simp [test] at * <;> grind

theorem independence (b d : Prop) :
    (test «rabi» (¬b) d ∨ test «rabi» b (¬d)) ↔ (b ↔ d) := by
  simp [test] at * <;> grind

end Talmud.VestmentObjections
