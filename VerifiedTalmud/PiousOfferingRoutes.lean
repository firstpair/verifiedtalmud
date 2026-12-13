import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 10a:6-7. Rabbi Yehuda explains the pious choice of naziriteship to incur a sin offering while Rabbi Shimon confines their gifts to voluntary offerings.
MODEL: Compare reported avenues for otherwise available voluntary gifts g and the special sin-offering aim s via naziriteship. Hold ordinary fault absent. This tests explanatory reach not available vows in general.
-/
namespace Talmud.PiousOfferingRoutes
open Catalog

def test (v : Person) (g s : Prop) := g ∨ (v=«rabbi-yehudah-b-ilai» ∧ s)

theorem criterion (g s : Prop) :
    test «rabbi-yehudah-b-ilai» g s ∧ ¬test «shimon-bar-yochai» g s ↔ ¬g ∧ s := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s : Prop) :
    (test «rabbi-yehudah-b-ilai» True s ∧ ¬test «rabbi-yehudah-b-ilai» False s ↔ ¬s) ∧ test «shimon-bar-yochai» True s ∧ ¬test «shimon-bar-yochai» False s := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PiousOfferingRoutes
