import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 1:5:3. Rabbi Mattaniah limits Rabbi Yohanan’s laundry exception by local practice.
MODEL: Apply the explicit private-area reservation to both tests and restrict to laundering.
-/
namespace Talmud.CourtyardLaundryScope
open Catalog

def test (v : Person) (w p : Prop) := ¬p ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rebbi-mattaniah» ∧ w)

theorem criterion (w p : Prop) :
    test «rabbi-yochanan-b-napacha» w p ∧ ¬test «rebbi-mattaniah» w p ↔ ¬w ∧ ¬p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-mattaniah»] at * <;> grind

theorem boundary (w p : Prop) :
    ¬test «rebbi-mattaniah» w p ∧ test «rebbi-mattaniah» w False ↔ p ∧ w := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-mattaniah»] at * <;> grind

end Talmud.CourtyardLaundryScope
