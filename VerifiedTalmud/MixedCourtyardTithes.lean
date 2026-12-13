import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 2:1:9. The alignment of Rabbi Yehuda and Rabbi Nehemiah leads to a place-by-place courtyard test.
MODEL: Use two locations, each marked by embarrassment about eating there. Compare local obligation with a hypothetical whole-yard permission to eat informally if embarrassed throughout.
-/
namespace Talmud.MixedCourtyardTithes
open Catalog

def test (v w : Person) (l a b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-nehemiyah» ∧ (¬a ∨ ¬l ∧ ¬b)

theorem criterion (a b : Prop) :
    test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» False a b ∧ ¬test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» True a b ↔ a ∧ ¬b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» True a b ↔ test «rabbi-yehudah-b-ilai» «rabbi-nehemiyah» True b a) ↔ (a ↔ b) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> grind

end Talmud.MixedCourtyardTithes
