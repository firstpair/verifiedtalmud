import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 11a:5-6. Rabbi Yehuda and Rabbi Nehemiah offer two readings of Joshua’s writing without the passage assigning them individually.
MODEL: First flag selects the final eight verses. The second makes the scroll the destination. A third records prior Torah text as a source for the cities account. This models the supplied alternatives only.
-/
namespace Talmud.JoshuaWritingLocative
open Catalog

def test (v w : Person) (e d s : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-nehemiyah» ∧ ((e ∧ d) ∨ (¬e ∧ ¬d ∧ s))

theorem criterion (d s : Prop) :
    test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» True d s ∨ test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» False d s ↔ d ∨ s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

theorem boundary (e d s : Prop) (h : test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» e d s) :
    (test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» (¬e) (¬d) s ↔ s) ∧ ¬test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» (¬e) d s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

end Talmud.JoshuaWritingLocative
