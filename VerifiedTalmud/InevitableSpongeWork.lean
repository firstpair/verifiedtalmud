import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 143a:9-10. The sponge prohibition is compatible with Rabbi Shimon as well as Rabbi Yehuda when the secondary effect is inevitable.
MODEL: Model only the intent objection. Track intended and inevitable effects independently. Other prohibitions are held fixed.
-/
namespace Talmud.InevitableSpongeWork
open Catalog

def test (v : Person) (i e : Prop) := v=«shimon-bar-yochai» ∧ (i ∨ e) ∨ v=«rabbi-yehudah-b-ilai»

theorem criterion (i e : Prop) :
    test «rabbi-yehudah-b-ilai» i e ∧ ¬test «shimon-bar-yochai» i e ↔ ¬i ∧ ¬e := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (i : Prop) :
    (test «shimon-bar-yochai» i True ∧ ¬test «shimon-bar-yochai» i False) ∧ (test «rabbi-yehudah-b-ilai» i True ↔ test «rabbi-yehudah-b-ilai» i False) ↔ ¬i := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.InevitableSpongeWork
