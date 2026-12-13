import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:1:10. Rabbi permits the local fast without changing the prayer formula and Rabbi Yirmeyah suggests the hearing-prayer blessing.
MODEL: Test preservation of standard wording with insertion there or in extra blessings. Mark disputed permission to insert in the regular blessing explicitly.
-/
namespace Talmud.LocalFastPrayer
open Catalog

def test (v w : Person) (r x a : Prop) := v=«rabi» ∧ w=«rabbi-yirmeyah» ∧ ((¬r ∨ a) ∧ (r ∨ x))

theorem criterion (r x : Prop) :
    test «rabi» «rabbi-yirmeyah» r x True ∧ ¬test «rabi» «rabbi-yirmeyah» r x False ↔ r := by
  simp [test,«rabi»,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (r x : Prop) (q : test «rabi» «rabbi-yirmeyah» r x False) :
    x ∧ ¬r ∧ test «rabi» «rabbi-yirmeyah» r x True := by
  simp [test,«rabi»,«rabbi-yirmeyah»] at * <;> grind

end Talmud.LocalFastPrayer
