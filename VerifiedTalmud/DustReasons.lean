import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 39a:4. Rabba cites hot ashes, Rav Yosef cites displacement of earth. Loose earth distinguishes them.
MODEL: Treat displacement as a case-specific flag independent of resemblance to ashes. Compare objections alone.
-/
namespace Talmud.DustReasons
open Catalog

def test (v : Person) (similar moved : Prop) := if v=«rabbah-b-nachmani» then similar else moved

theorem disjoint (a m : Prop) :
    ¬(test «rabbah-b-nachmani» a m ↔ test «rav-yosef-b-chiyya» a m) ↔ ¬(a ↔ m) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem loose (a m : Prop) :
    (test «rabbah-b-nachmani» a m ∧ ¬test «rav-yosef-b-chiyya» a m) ↔ a ∧ ¬m := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.DustReasons
