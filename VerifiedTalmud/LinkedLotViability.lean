import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 62a:11. Rabbi Yehuda makes either loss disable use of the remaining counterpart.
MODEL: Track initial availability of blood and the designated counterpart. Require both for continued performance with this pair.
-/
namespace Talmud.LinkedLotViability
open Catalog

def test (v : Person) (b g : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (b ∧ g)

theorem criterion (b g : Prop) :
    ¬test «rabbi-yehudah-b-ilai» b g ∧ (test «rabbi-yehudah-b-ilai» True g ∨ test «rabbi-yehudah-b-ilai» b True) ↔ ¬(b ↔ g) := by
  simp [test] at * <;> grind

theorem boundary (b g : Prop) :
    ¬test «rabbi-yehudah-b-ilai» True g ∧ ¬test «rabbi-yehudah-b-ilai» b True ↔ ¬b ∧ ¬g := by
  simp [test] at * <;> grind

end Talmud.LinkedLotViability
