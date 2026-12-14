import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 46a:6-7. Rabbi Abba’s challenge to Ulla is answered by treating both lots as unstamped commodities.
MODEL: Separate stock availability from unstamped status of each lot, modeling this exchange rationale alone.
-/
namespace Talmud.UnstampedExchange
open Catalog

def test (v w : Person) (h x y : Prop) := v=«rabbi-abba» ∧ w=«ulla» ∧ (h ∧ x ∧ y)

theorem criterion (h x y : Prop) :
    test «rabbi-abba» «ulla» h True y ∧ ¬test «rabbi-abba» «ulla» h x y ↔ h ∧ ¬x ∧ y := by
  simp [test,«rabbi-abba»,«ulla»] at * <;> grind

theorem boundary (h x y : Prop) :
    test «rabbi-abba» «ulla» h x y ∨ test «rabbi-abba» «ulla» h (¬x) (¬y) ↔ h ∧ (x ↔ y) := by
  simp [test,«rabbi-abba»,«ulla»] at * <;> grind

end Talmud.UnstampedExchange
