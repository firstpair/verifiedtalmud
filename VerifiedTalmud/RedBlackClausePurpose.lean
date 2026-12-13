import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 21a:16-18. The objection to Rabbi Yohanan asks whose view needs the red and black clause given Rabbi Yehuda’s treatment of green and white.
MODEL: Let g be the stronger premise that Rabbi Yehuda includes green and white, and d dissent by the Rabbis about red and black. A nonredundant clause must teach something for at least one side. Under the stated inference g eliminates the Rabbi Yehuda explanation.
-/
namespace Talmud.RedBlackClausePurpose
open Catalog

def test (v w : Person) (g d y : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((g → ¬y) ∧ (y ∨ d))

theorem criterion (g y : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» g False y ↔ ¬g ∧ y := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d y : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True d y) :
    d ∧ ¬y ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» True False y := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.RedBlackClausePurpose
